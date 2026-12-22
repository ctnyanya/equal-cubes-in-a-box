# Lean formalization

Lean 4.36.0 with Mathlib v4.36.0. `lake-manifest.json` pins all dependencies.

```bash
lake exe cache get
```

```bash
lake build
```

There is no `sorry`, no `native_decide` and no custom axiom. `Final.lean` ends with `#print axioms`, which reports only `propext`, `Classical.choice` and `Quot.sound`. Every file also passes `leanchecker`, which replays the proofs in the Lean kernel; run it on one file at a time, for example:

```bash
lake env leanchecker Final
```

## What is stated (`Defs.lean`)

Cubes may be **rotated and placed anywhere** in Euclidean 3-space, and the sides of the box may be **any real numbers**.

- `box a b c`: the solid box [0,a] × [0,b] × [0,c].
- `IsCube s K`: `K` is the image of [0,s]³ under an isometry of space.
- `Fills n k a b c`: there are `k` cubes of each of the sides 1, …, n whose union is the box and whose interiors are pairwise disjoint.

## Main theorems (`Final.lean`)

| Name | Statement |
|---|---|
| `main` | 24 is the least k > 0 such that `Fills 4 k a b c` for some a, b, c. That is, **c(1,4) = 24** |
| `box_unique` | if `Fills 4 24 a b c`, then a, b, c are 8, 12, 25 in some order |
| `lower_bound_five` | if k > 0 and `Fills 5 k a b c`, then k ≥ 18. That is, **c(1,5) ≥ 18** |

`main` includes the existence of the tiling with 24 cubes of each size (`fills_24`).

## Files

- `Straight.lean`: no cube is tilted. Take the lowest vertex of all tilted cubes, where "lowest" means the smallest coordinate sum. Near it, only the positive octant can be filled by tilted cubes, so that cube is not tilted after all.
- `Transfer.lean`: from real positions to an integer grid. Take the points of a shifted integer grid that avoids all faces. A cube of side s contains exactly s × s × s of them, so the tiling becomes a tiling of an integer grid.
- `Grid.lean`: integer tilings and the weight argument.
- `Four.lean`: the weights for sides 1 to 4. `Five.lean`: the weights for sides 1 to 5.
- `Final.lean`: the tiling with 24 of each size and the main theorems.

## Differences from the written proof

- Step 0(b) is replaced by the shifted grid, which gives integer positions directly.
- Steps 1, 2 and 5 all use weights. The weights for Step 5 are in the remark after Step 5 of [`PROOF.md`](../PROOF.md), and Step 4 is not needed.
