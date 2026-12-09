# The proof data, and a 40-line Python checker

    G = < a, b | a^3,  a b a b^-3 a^-1 b^-1 >        relators `aaa`, `abaBBBAB`
    z = b a^-1 b^-1 a  (`bABa`)                      R22 = `aBaBaBBAbbaBabABaBABAB`

A capital letter is an inverse.  (G is the group `aaa,abaBABBB` of the census,
of order 86184, in the form used in the paper.)

## Relator lists

A relator list starts with the given relators; every later line names two
earlier lines and follows from them by one small step:

    if A = 1 and B = 1 then  A * U * B * U^-1 = 1

after cancelling `x x^-1` and reading the word as a cycle.  Line format:
`WORD` for a given relator, or `WORD i j U`: WORD follows from lines i and j
(numbered from 1, a minus sign means the inverse) with the word U (`-` if
empty).

| file | given | last line (the result) | lines |
|---|---|---|---|
| `R22_from_z171.txt.bz2` | `aaa`, `abaBBBAB`, z^171 | R22 | 2,461,528 |
| `R22_gives_z171.txt` | `aaa`, `abaBBBAB`, R22 | z^171 | 13,624 |
| `czc.txt` | `aaa`, `abaBBBAB` | c z c^-1 z^8, c = `aBAbbbabA` | 167 |
| `wzw.txt` | `aaa`, `abaBBBAB` | w z w^-1 z^2, w = `ABBA` | 7 |

`check.py` verifies every line and prints it as `rela, relb => relc`
(about 20 seconds for the big list; the output is 400 MB, so keep the end):

    bzip2 -dc R22_from_z171.txt.bz2 | python3 check.py /dev/stdin | tail -3
    python3 check.py R22_gives_z171.txt | tail -1
    python3 check.py czc.txt

The first two lists together say that adding z^171 to G gives the same group
as adding R22; that group has order 86184 by coset enumeration.

## The other files

The Lean proof (`../../lean`) reads the same two relator lists, and also

* `table.txt`: 28 rows `i r_i i.a i.A i.b i.B` (a word r_i and four row numbers);
* `schreier.cert.bz2`: a derivation, from the two relators alone, of z^513 = 1
  and of the 112 statements "r_i x r_j^-1 commutes with z^171" (j = i.x).  It
  is in the chain format of `../../lean/KBCheck/Basic.lean`, because its words
  are long (as a relator list it would be 724 MB).  Its two relators are
  written `AAA` and `AbabbbAB`, the inverses of ours up to rotation;
* `words.txt`: the 31 words of the last step of the proof (`-` is the empty word).

`SHA256SUMS` lists checksums of the files as stored here.
