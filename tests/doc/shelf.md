# shelf

## `fixed int capacity = 40`

The most books a shelf can hold.

## `datatype Cover { Hard, Soft, Worn(int years) }`

How a book is kept.

## `class Shelf`

A shelf of books, by title.
Titles are kept in the order they were put on the shelf.

### `string room = "hall"`

Where the shelf stands.

### `Shelf()`

An empty shelf.

### `void add(string title) requires len(titles) < capacity`

Puts a book at the end.

### `int count() ensures result >= 0`

How many books there are.

## `interface Readable`

Anything that can be read aloud.

### `string text()`

The text to read.

## `int shortest(string[] titles) requires len(titles) > 0`

## `string[] words(string title)`

The words of a title.

Spaces separate them.

