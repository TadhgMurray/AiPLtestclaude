// The native code generator's executable writer. It starts from the run-time
// image (a static, non-PIE executable built with the compiler), finds the csn_*
// functions in its symbol table, and writes the image with three more loadable
// segments (the program's code, read-only data and data) and its program header
// filled in.
#include "x64.h"
#include <elf.h>
#include <sys/stat.h>

static uint8_t *img;
static size_t img_len;
static Elf64_Ehdr *eh;
static Elf64_Shdr *sh;
static Elf64_Phdr *ph;
static const char *img_path;

void rt_load_image(const char *path) {
    img_path = path;
    FILE *f = fopen(path, "rb");
    if (!f) fatal("cannot read the native run-time image `%s` (set CSAFE_NATIVE_RT to its path)", path);
    fseek(f, 0, SEEK_END);
    long n = ftell(f);
    fseek(f, 0, SEEK_SET);
    img = xalloc((size_t)n);
    if (n <= 0 || fread(img, 1, (size_t)n, f) != (size_t)n) fatal("cannot read the native run-time image `%s`", path);
    fclose(f);
    img_len = (size_t)n;
    eh = (Elf64_Ehdr *)img;
    if (img_len < sizeof *eh || memcmp(eh->e_ident, ELFMAG, SELFMAG) != 0 || eh->e_ident[EI_CLASS] != ELFCLASS64 ||
        eh->e_machine != EM_X86_64 || eh->e_type != ET_EXEC)
        fatal("`%s` is not a static x86-64 executable", path);
    sh = (Elf64_Shdr *)(img + eh->e_shoff);
    ph = (Elf64_Phdr *)(img + eh->e_phoff);
}

uint64_t rt_sym(const char *name) {
    for (int i = 0; i < eh->e_shnum; i++) {
        if (sh[i].sh_type != SHT_SYMTAB) continue;
        Elf64_Sym *syms = (Elf64_Sym *)(img + sh[i].sh_offset);
        const char *strs = (const char *)(img + sh[sh[i].sh_link].sh_offset);
        size_t n = sh[i].sh_size / sizeof(Elf64_Sym);
        for (size_t k = 0; k < n; k++)
            if (syms[k].st_name && strcmp(strs + syms[k].st_name, name) == 0 && syms[k].st_value) return syms[k].st_value;
    }
    fatal("the native run-time image `%s` has no `%s`", img_path, name);
}

uint64_t rt_image_end(void) {
    uint64_t end = 0;
    for (int i = 0; i < eh->e_phnum; i++)
        if (ph[i].p_type == PT_LOAD && ph[i].p_vaddr + ph[i].p_memsz > end) end = ph[i].p_vaddr + ph[i].p_memsz;
    return end;
}

static size_t file_off(uint64_t addr) {
    for (int i = 0; i < eh->e_phnum; i++)
        if (ph[i].p_type == PT_LOAD && addr >= ph[i].p_vaddr && addr + 8 <= ph[i].p_vaddr + ph[i].p_filesz)
            return ph[i].p_offset + (addr - ph[i].p_vaddr);
    fatal("internal error: native code generator: address %#llx is not in the image's file", (unsigned long long)addr);
}

int64_t rt_word(const char *name) {
    int64_t v;
    memcpy(&v, img + file_off(rt_sym(name)), 8);
    return v;
}

static int cmp_phdr(const void *a, const void *b) {
    const Elf64_Phdr *x = a, *y = b;
    bool lx = x->p_type == PT_LOAD, ly = y->p_type == PT_LOAD;
    if (lx != ly) return lx ? -1 : 1;
    if (!lx) return 0;
    return x->p_vaddr < y->p_vaddr ? -1 : x->p_vaddr > y->p_vaddr;
}

void write_executable(const char *out, uint64_t entry, uint64_t locs, uint64_t prog_flags) {
    // the new segments go after the image's bytes, each on its own page
    size_t off[3];
    size_t pos = (img_len + 0xfff) & ~(size_t)0xfff;
    static const int which[3] = { SEG_CODE, SEG_RO, SEG_DATA };
    for (int i = 0; i < 3; i++) {
        // file offset and address must agree modulo the page size
        size_t want = (size_t)(seg_base[which[i]] & 0xfff);
        pos = (pos & ~(size_t)0xfff) + want;
        if (pos < img_len) pos += 0x1000;
        off[i] = pos;
        pos += (size_t)segs[which[i]].len;
        pos = (pos + 0xfff) & ~(size_t)0xfff;
    }
    size_t total = off[2] + (size_t)segs[SEG_DATA].len;
    uint8_t *buf = xalloc(total);
    memcpy(buf, img, img_len);
    for (int i = 0; i < 3; i++) memcpy(buf + off[i], segs[which[i]].d, (size_t)segs[which[i]].len);

    // the program header the image's main() reads
    size_t p = file_off(rt_sym("csn_prog"));
    memcpy(buf + p, &entry, 8);
    memcpy(buf + p + CSN_P_LOCS, &locs, 8);
    memcpy(buf + p + CSN_P_FLAGS, &prog_flags, 8);

    // Three more PT_LOAD entries, in the slots of headers a static program can do without
    // (notes first; the unwinding table only if there are not enough notes). The headers the
    // C library reads when the program starts stay as they are: PT_TLS, from which it makes
    // each thread's storage (the image's bytes it describes are copied unchanged above),
    // PT_GNU_RELRO and PT_GNU_STACK. It finds the table through the kernel (AT_PHDR), which
    // takes it from the first loadable segment, still the image's own.
    Elf64_Ehdr *e = (Elf64_Ehdr *)buf;
    Elf64_Phdr *phs = (Elf64_Phdr *)(buf + e->e_phoff);
    int used = 0;
    static const uint32_t flags[3] = { PF_R | PF_X, PF_R, PF_R | PF_W };
    for (int pass = 0; pass < 2 && used < 3; pass++) {
        for (int i = 0; i < e->e_phnum && used < 3; i++) {
            uint32_t t = phs[i].p_type;
            bool spare = pass == 0 ? (t == PT_NOTE || t == PT_GNU_PROPERTY) : (t == PT_GNU_EH_FRAME || t == PT_NULL);
            if (!spare) continue;
            Elf64_Phdr *q = &phs[i];
            memset(q, 0, sizeof *q);
            q->p_type = PT_LOAD;
            q->p_flags = flags[used];
            q->p_offset = off[used];
            q->p_vaddr = q->p_paddr = seg_base[which[used]];
            q->p_filesz = q->p_memsz = (uint64_t)segs[which[used]].len;
            q->p_align = 0x1000;
            used++;
        }
    }
    if (used < 3) fatal("the native run-time image has no room for more program headers");
    // loadable segments in address order
    qsort(phs, e->e_phnum, sizeof *phs, cmp_phdr);

    FILE *f = fopen(out, "wb");
    if (!f) fatal("cannot write `%s`", out);
    if (fwrite(buf, 1, total, f) != total) fatal("cannot write `%s`", out);
    fclose(f);
    chmod(out, 0755);
}
