# types

## `type Index = int where value >= 0`

A position in a list: never negative.

## `type Meters = float`

Another name for a float.

## `type Grid[T] = map[(int, int), T]`

A map from places on a grid.

## `int? at(int[] xs, Index i)`

The item at `i`, or `none`.

