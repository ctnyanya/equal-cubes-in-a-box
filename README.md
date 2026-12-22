# Filling a box with equally many cubes of sides 1, 2, 3, 4

[中文说明](README.zh.md)

**Problem.** Take the same number of cubes of each of the sides 1, 2, 3 and 4, and fill a rectangular box with no gaps. How many of each size do you need at least?

**Answer: 24.** A box of size 8×12×25 works, and nothing with 23 or fewer of each size does.

![24 cubes of each size filling an 8×12×25 box](images/tiling.png)

The problem is from Erich Friedman's Math Magic, [May 2005](https://erich-friedman.github.io/mathmagic/0505.html), where the answer is called c(1,4). Before this result, the table there gave c(1,4) as "10-24", with a note that Michael Beeler showed c(1,4) > 10. The page was updated on 22 December 2026 and now lists c(1,4) = 24 and c(1,5) as "18-32".

## What is new

- **New:** a proof that 24 is optimal, so **c(1,4) = 24**. For 24 of each size, 8×12×25 is also the only possible box.
- **New:** a better lower bound for cubes of sides 1 to 5, **c(1,5) ≥ 18**. The table used to give "2-32". The upper bound 32 is unchanged.
- **Not new:** the tiling with 24 of each size, which is already on the Math Magic page.

## Status

- The proof, the Lean formalization and the programs were produced by Claude, an AI model made by Anthropic, at the request of the repository owner.
- **No human mathematician has reviewed this work yet.** Corrections are welcome; please open an issue.
- All results listed as new above are fully formalized in Lean 4. The Lean statement allows rotated cubes and boxes with arbitrary real sides.
- A search on 22 December 2026 (arXiv, OEIS, web, GitHub) found no earlier solution. That does not rule out unpublished or unindexed work.

## The idea

![Red slices](images/red-slices.png)

The volume must be 100k, so for k ≤ 23 there are only 199 possible boxes. They are excluded in three groups:

1. **A side of length 4 to 7** (172 boxes). The gaps next to the big cubes are larger than the total volume of the small cubes that fit there.
2. **A side of length 10** (23 boxes). Cut the box into 10 slices and paint slices 3, 4, 7, 8 red. One cube of each size needs at least 32 + 9 = 41 red cells, but on average only 40 are available.
3. **The other 4 boxes have a side of length 8.** Paint slices 3 and 6 red. Now the red cells are exactly enough, so these slices contain only cubes of sides 3 and 4, and each box leads to a contradiction.

The full proof is in [`PROOF.md`](PROOF.md). It is elementary and does not depend on a computer. An appendix proves c(1,5) ≥ 18 in the same way.

## Contents

| Path | What it is |
|---|---|
| [`PROOF.md`](PROOF.md) | Complete written proof ([Chinese version](PROOF.zh.md)) |
| [`lean/`](lean/) | Lean 4 formalization of c(1,4) = 24, the uniqueness of the box, and c(1,5) ≥ 18 |
| [`demo/index.html`](demo/index.html) | Interactive 3D page. Download it and open it in a browser; it works offline ([Chinese version](demo/index.zh.html)) |
| [`prove/`](prove/) | The two search methods |
| [`verify/`](verify/) | Independent checks |
| [`data/`](data/) | Coordinates of the tiling, results for all boxes, certificates |

## Checking it yourself

**Lean** (Lean 4.36.0, Mathlib v4.36.0). In `lean/`:

```bash
lake exe cache get
```

```bash
lake build
```

The build ends by printing the axioms used by the main theorems. They are `propext`, `Classical.choice` and `Quot.sound`, the standard axioms of Lean. There is no `sorry` and no `native_decide`. See [`lean/README.md`](lean/README.md) for the exact statements.

**Other checks.** These need only Python 3 and Node.js and finish in seconds.

The tiling, checked by two programs that share no code:

```bash
python3 verify/check_tiling_grid.py data/tiling-24.json
```

```bash
node verify/check_tiling_pairs.js data/tiling-24.csv 8 12 25
```

The individual claims in the written proof:

```bash
python3 verify/check_steps.py
```

The weights used in the appendix and in Lean:

```bash
python3 verify/check_weights.py
```

The integer weight certificates for all 225 impossible boxes with k ≤ 24:

```bash
python3 verify/check_cert.py data/certificates.jsonl
```

The comparison of both methods, box by box:

```bash
python3 verify/summary.py
```

To repeat the exhaustive search for one box, here 8×11×25 with k = 22 (needs `pip install ortools`):

```bash
python3 prove/cpsat.py 4 22 8 11 25 600 4
```

Both methods were first tested on the known values c(1,2) = 4 and c(1,3) = 8. One calibration box (6×6×6 with 6 cubes of each of the sides 1, 2, 3) has no weight certificate and is excluded by the plain search [`prove/dfs.cpp`](prove/dfs.cpp).

## Sides 1 to 5

The appendix of [`PROOF.md`](PROOF.md) proves c(1,5) ≥ 18, and [`lean/Five.lean`](lean/Five.lean) formalizes it. No tiling with fewer than 32 of each size was found, so the answer is still open between 18 and 32.

An earlier computer check is also included. It has integer weight certificates for 373 of the 386 boxes with k ≤ 31, including all 157 boxes with k ≤ 17:

```bash
python3 verify/check_cert.py data/certificates-1to5.jsonl.gz
```

## License

[Apache License 2.0](LICENSE). The pages in `demo/` include [three.js](https://threejs.org), which is under the MIT license.
