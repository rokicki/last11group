# Results

f(n) = largest order of a finite group with a presentation of total relator length n.

| n | presentations | finite | infinite | unresolved | f(n) | attained by |
|---|---|---|---|---|---|---|
| 1 | 0 | 0 | 0 | 0 | 1 | `(empty presentation)` |
| 2 | 1 | 1 | 0 | 0 | 2 | `aa` |
| 3 | 1 | 1 | 0 | 0 | 3 | `aaa` |
| 4 | 1 | 1 | 0 | 0 | 4 | `aaaa` |
| 5 | 3 | 3 | 0 | 0 | 5 | `aaaaa` |
| 6 | 12 | 7 | 5 | 0 | 6 | `aa,abbb, aaa,abb, aaaaaa` |
| 7 | 33 | 26 | 7 | 0 | 9 | `aaa,abbb` |
| 8 | 115 | 70 | 45 | 0 | 27 | `aaa,abAbb` |
| 9 | 414 | 298 | 116 | 0 | 144 | `aaa,abaBBB` |
| 10 | 1950 | 1160 | 790 | 0 | 1080 | `aaa,abaBBBB` |
| 11 | 9579 | 6327 | 3252 | 0 | 2361960 | `aaaa,abaBABB, aaaa,ababbaB` |

How infiniteness was proved (all n together):

| proof | presentations |
|---|---|
| infinite abelianisation | 2265 |
| derived subgroup has infinite abelianisation | 1900 |
| subgroup of index 6 with infinite abelianisation | 44 |
| subgroup of index 7 with infinite abelianisation | 1 |
| subgroup of index 9 with infinite abelianisation | 1 |
| subgroup of index 10 with infinite abelianisation | 4 |

## Groups by the shortest length at which they appear

Groups are told apart by order and small-group id where GAP has one, otherwise by order and structure description.

| relators | length | order | id | structure |
|---|---|---|---|---|
| `aa` | 2 | 2 | 2,1 | C2 |
| `aaa` | 3 | 3 | 3,1 | C3 |
| `aaaa` | 4 | 4 | 4,1 | C4 |
| `aaaaa` | 5 | 5 | 5,1 | C5 |
| `aaaaaa` | 6 | 6 | 6,2 | C6 |
| `aa,abaBB` | 7 | 6 | 6,1 | S3 |
| `aaaaaaa` | 7 | 7 | 7,1 | C7 |
| `aa,abbbb` | 7 | 8 | 8,1 | C8 |
| `aaa,abbb` | 7 | 9 | 9,1 | C9 |
| `aa,bb,abab` | 8 | 4 | 4,2 | C2 x C2 |
| `aabb,abaB` | 8 | 8 | 8,4 | Q8 |
| `aa,abbbbb` | 8 | 10 | 10,2 | C10 |
| `aaa,abbbb` | 8 | 12 | 12,2 | C12 |
| `aa,ababbb` | 8 | 16 | 16,6 | C8 : C2 |
| `aa,abaBBB` | 8 | 16 | 16,8 | QD16 |
| `aaa,abABB` | 8 | 21 | 21,1 | C7 : C3 |
| `aaa,abaBB` | 8 | 24 | 24,3 | SL(2,3) |
| `aaa,abAbb` | 8 | 27 | 27,4 | C9 : C3 |
| `aa,abbaBBB` | 9 | 10 | 10,1 | D10 |
| `aab,aBBBBB` | 9 | 11 | 11,1 | C11 |
| `abaB,aaabb` | 9 | 12 | 12,1 | C3 : C4 |
| `aaab,aBBBB` | 9 | 13 | 13,1 | C13 |
| `aaa,abbbbb` | 9 | 15 | 15,1 | C15 |
| `aaaa,abbbb` | 9 | 16 | 16,1 | C16 |
| `aa,ababbaB` | 9 | 20 | 20,3 | C5 : C4 |
| `aa,ababbbb` | 9 | 30 | 30,1 | C5 x S3 |
| `aa,abaBBBB` | 9 | 30 | 30,2 | C3 x D10 |
| `aaa,ababbb` | 9 | 36 | 36,6 | C3 x (C3 : C4) |
| `aaaa,abAbb` | 9 | 60 | 60,6 | C3 x (C5 : C4) |
| `aaaa,abABB` | 9 | 60 | 60,7 | C15 : C4 |
| `aaa,abABBB` | 9 | 78 | 78,2 | C2 x (C13 : C3) |
| `aaa,abAbbb` | 9 | 84 | 84,2 | C4 x (C7 : C3) |
| `aaaa,abaBB` | 9 | 96 | 96,67 | SL(2,3) : C4 |
| `aaa,abaBBB` | 9 | 144 | 144,121 | C3 x (C2 . S4 = SL(2,3) . C2) |
| `aa,abaB,bbbb` | 10 | 8 | 8,2 | C4 x C2 |
| `aa,abab,bbbb` | 10 | 8 | 8,3 | D8 |
| `aaa,bbb,abAB` | 10 | 9 | 9,2 | C3 x C3 |
| `aaa,bbb,abab` | 10 | 12 | 12,3 | A4 |
| `aa,abbbbbbb` | 10 | 14 | 14,2 | C14 |
| `abaB,aaaabb` | 10 | 16 | 16,9 | Q16 |
| `aaaab,aBBBB` | 10 | 17 | 17,1 | C17 |
| `aaa,abbbbbb` | 10 | 18 | 18,2 | C18 |
| `aaaa,abbbbb` | 10 | 20 | 20,2 | C20 |
| `aabb,abaBaB` | 10 | 24 | 24,1 | C3 : C8 |
| `aabb,aaaBaB` | 10 | 24 | 24,11 | C3 x Q8 |
| `aa,ababbbbb` | 10 | 48 | 48,26 | C3 x QD16 |
| `aa,ababaBBB` | 10 | 48 | 48,29 | GL(2,3) |
| `aa,abaBBaBB` | 10 | 48 | 48,33 | ((C4 x C2) : C2) : C3 |
| `aa,abaBBBBB` | 10 | 48 | 48,5 | C24 : C2 |
| `aa,ababbbaB` | 10 | 54 | 54,6 | C9 : C6 |
| `aaa,abbABBB` | 10 | 57 | 57,1 | C19 : C3 |
| `aaaa,ababbb` | 10 | 64 | 64,45 | C8 . D8 = C4 . (C8 x C2) |
| `abab,aaaBBB` | 10 | 96 | 96,74 | ((C8 x C2) : C2) : C3 |
| `aaa,abbAbbb` | 10 | 105 | 105,1 | C5 x (C7 : C3) |
| `aaa,ababbbb` | 10 | 120 | 120,15 | C5 x SL(2,3) |
| `aaa,abAbbAB` | 10 | 126 | 126,8 | (C7 : C3) x S3 |
| `aaaaa,abABB` | 10 | 155 | 155,1 | C31 : C5 |
| `aaaaa,abAbb` | 10 | 165 | 165,1 | C3 x (C11 : C5) |
| `aaa,abABBBB` | 10 | 189 | 189,5 | C7 : (C9 : C3) |
| `aaa,abAbbbb` | 10 | 195 | 195,1 | C5 x (C13 : C3) |
| `aaaa,abAbbb` | 10 | 320 | 320,184 | C5 : (C16 : C4) |
| `aaaa,abABBB` | 10 | 320 | 320,186 | C5 : (C16 : C4) |
| `aaa,ababbaB` | 10 | 336 | 336,210 | C2 x ((C2 x C2 x C2) : (C7 : C3)) |
| `aaa,abbaBBB` | 10 | 360 | 360,51 | C3 x SL(2,5) |
| `aaaaa,abaBB` | 10 | 600 | 600,54 | C5 x SL(2,5) |
| `aaa,abaBBBB` | 10 | 1080 | 1080,63 | C9 x SL(2,5) |
| `aa,abbbaBBBB` | 11 | 14 | 14,1 | D14 |
| `aabAb,abaBBB` | 11 | 18 | 18,3 | C3 x S3 |
| `aaab,aBBBBBB` | 11 | 19 | 19,1 | C19 |
| `abaB,aaaaabb` | 11 | 20 | 20,1 | C5 : C4 |
| `aaa,abbbbbbb` | 11 | 21 | 21,2 | C21 |
| `aaa,abab,bbbb` | 11 | 24 | 24,12 | S4 |
| `aaaa,abbbbbb` | 11 | 24 | 24,2 | C24 |
| `aaaaa,abbbbb` | 11 | 25 | 25,1 | C25 |
| `aaa,abbb,bccc` | 11 | 27 | 27,1 | C27 |
| `aa,bbcc,abcbC` | 11 | 32 | 32,15 | C4 . D8 = C4 . (C4 x C2) |
| `aa,bbcc,abbbC` | 11 | 32 | 32,17 | C16 : C2 |
| `aaa,ababbaBB` | 11 | 39 | 39,1 | C13 : C3 |
| `aa,abbabbbbb` | 11 | 42 | 42,3 | C7 x S3 |
| `aa,abbaBBBBB` | 11 | 42 | 42,4 | C3 x D14 |
| `aaabb,aBaBBB` | 11 | 48 | 48,1 | C3 : C16 |
| `aa,bbcc,abaBc` | 11 | 48 | 48,17 | (C3 x Q8) : C2 |
| `aabAb,abbbaB` | 11 | 48 | 48,28 | C2 . S4 = SL(2,3) . C2 |
| `aaaaa,aabaBB` | 11 | 55 | 55,1 | C11 : C5 |
| `aa,ababbbbbb` | 11 | 70 | 70,1 | C7 x D10 |
| `aa,abaBBBBBB` | 11 | 70 | 70,2 | C5 x D14 |
| `aaabb,abaBaB` | 11 | 72 | 72,3 | Q8 : C9 |
| `aa,abaBBaBBB` | 11 | 72 | 72,39 | (C3 x C3) : C8 |
| `aaaaa,ababbb` | 11 | 100 | 100,6 | C5 x (C5 : C4) |
| `abab,aaaBaBB` | 11 | 112 | 112,41 | C2 x ((C2 x C2 x C2) : C7) |
| `aa,ababbbbaB` | 11 | 136 | 136,12 | C17 : C8 |
| `aaa,ababbABB` | 11 | 168 | 168,43 | (C2 x C2 x C2) : (C7 : C3) |
| `aaa,abABBaBB` | 11 | 171 | 171,3 | C19 : C9 |
| `aa,abbc,aBCCC` | 11 | 240 | 240,103 | C5 x GL(2,3) |
| `aaaa,abbAbbb` | 11 | 260 | 260,5 | C5 x (C13 : C4) |
| `aaaa,abbABBB` | 11 | 260 | 260,6 | C5 : (C13 : C4) |
| `aaaa,aababbb` | 11 | 272 | 272,50 | C17 : C16 |
| `aaa,ababbbAB` | 11 | 333 | 333,? | C37 : C9 |
| `abab,aaaaBBB` | 11 | 336 | 336,116 | C7 x GL(2,3) |
| `aa,abbb,acbcc` | 11 | 342 | 342,7 | C19 : C18 |
| `aaa,abABBBBB` | 11 | 372 | 372,2 | C4 x (C31 : C3) |
| `aabAB,bbbbbb` | 11 | 378 | 378,13 | C7 : (C9 : C6) |
| `aaa,abAbbbbb` | 11 | 378 | 378,24 | C2 x (C7 : (C9 : C3)) |
| `aabaB,bbbbbb` | 11 | 378 | 378,8 | C7 : (C2 x (C9 : C3)) |
| `aaa,ababbbbb` | 11 | 432 | 432,240 | C9 x (C2 . S4 = SL(2,3) . C2) |
| `aa,ababaBBBB` | 11 | 480 | 480,221 | C8 . A5 = SL(2,5) . C4 |
| `aaaa,ababbbb` | 11 | 480 | 480,257 | C5 x (SL(2,3) : C4) |
| `aaa,abAbbbAB` | 11 | 657 | 657,3 | C73 : C9 |
| `aaaa,abAbbAB` | 11 | 680 | 680,38 | C5 : (C17 : C8) |
| `aaa,ababAbbb` | 11 | 960 | 960,5748 | ((C2 x C2) . (C2 x C2 x C2 x C2)) : C15 |
| `aaaa,abABBBB` | 11 | 1020 | 1020,15 | C3 x (C5 : (C17 : C4)) |
| `aaaa,abAbbbb` | 11 | 1020 | 1020,16 | C5 x (C3 : (C17 : C4)) |
| `aaaaa,abABBB` | 11 | 1210 | 1210,2 | C2 x (C121 : C5) |
| `aaaaa,abAbbb` | 11 | 1220 | 1220,2 | C4 x (C61 : C5) |
| `aaa,abAbaBBB` | 11 | 2880 | ? | SL(2,5) x SL(2,3) |
| `aaa,ababbbaB` | 11 | 10584 | ? | (C7 x C7) : (Q8 : (C9 : C3)) |
| `aaa,abaBABBB` | 11 | 86184 | ? | (C19 x PSL(2,8)) : C9 |
| `aaaa,ababbaB` | 11 | 2361960 | ? | ? |
