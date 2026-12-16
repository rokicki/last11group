# Short presentations of finite groups

Allan Wechsler asked on math-fun (June 2024, `doc/impetus.txt`): among finite
groups that have a presentation whose relators have total length n, how large
can the group be?  Call that f(n).

This repository enumerates every presentation of total relator length n for
n = 1..11, up to the obvious equivalences, and decides for each one whether the
group is finite (with its order) or infinite.

| n | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 |
|---|---|---|---|---|---|---|---|---|---|---|---|
| f(n) | 1 | 2 | 3 | 4 | 5 | 6 | 9 | 27 | 144 | 1080 | 2361960 |

This is sequence [A403614](https://oeis.org/A403614) of the OEIS.

The two hard cases at n = 11 are the subject of
[arXiv:2612.24883](https://arxiv.org/abs/2612.24883); the state of this
repository described there is tagged `arxiv-v1`.

Full tables are in `results/summary.md`; one line per presentation is in
`results/class<n>.txt`.

## Conventions

A presentation is a set of relators over generators `a, b, c, ...`; a capital
letter is the inverse.  Its length is the sum of the relator lengths.  Two
presentations are treated as the same if they differ by

* the order of the relators,
* rotating a relator or replacing it by its inverse,
* renaming generators, including swapping a generator with its inverse.

The following are left out, because the group is infinite or has a shorter
presentation (details in `src/enumerate.py`):

* relators that are not cyclically reduced, repeated relators, relators of length 1;
* relators of length 2 in two different generators (they only rename a generator);
* a generator that occurs exactly once in the whole presentation (it can be eliminated);
* fewer relators than generators (infinite);
* presentations whose generators split into two unrelated sets (free product).

## How each presentation is decided

`src/classify.g` (GAP), in this order:

1. abelianisation infinite: **infinite**;
2. coset enumeration over the trivial subgroup finishes: **finite**, order = number of cosets;
   the group is identified with `IdGroup` and `StructureDescription`;
3. the derived subgroup has infinite abelianisation: **infinite**;
4. some subgroup of index up to 6 (10 in a second pass) has infinite abelianisation: **infinite**.

For n <= 10 this settles everything.  At n = 11 it settles 9577 of the 9579
presentations.  The two left over are in `hard/`:

| presentation | group | order |
|---|---|---|
| `aaa,ababbbAB` | H(9,7) : C9 | 333 |
| `aaa,abaBABBB` | H(9,4) : C9 = (C19 x PSL(2,8)) : C9 | 86184 |

where H(n,m) are the Gilbert-Howie groups.  See `hard/README.md`.

## Reproducing

Needs Python 3 and GAP 4 (with the packages that ship with it).

    GAP=/path/to/gap python3 src/pipeline.py 11 8

enumerates (about 15 minutes for n = 11, in pure Python), classifies with 8 GAP
processes (about 3 minutes), and writes `data/`, `results/` and
`results/summary.md`.  The two hard cases are not recomputed by the pipeline;
their results are read from `hard/hard.txt`.

## Layout

    src/enumerate.py    canonical presentations of a given length
    src/classify.g      GAP: finite / infinite, with the proof used
    src/run.py          runs classify.g in parallel
    src/pipeline.py     everything for n = 1..N
    src/summarize.py    results/summary.md
    data/pres<n>.txt    the presentations
    results/            classification and summary
    hard/               the two length-11 presentations that need more
    doc/impetus.txt     the question

## Machine-checked proof for the hardest case

For `aaa, abaBABBB` (order 86184) the key relator is proved in Lean 4: see
`lean/README.md` and run `lean/verify.sh`.  The same derivation can be checked
with a 40-line Python script: see `hard/proof/README.md`.


## Licence

Dual-licensed under GPL version 3 or later, or MPL 2.0, at your choice: see
`LICENSE.md`.
