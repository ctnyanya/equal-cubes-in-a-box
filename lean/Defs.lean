import Mathlib

/-!
# Filling a box with equally many cubes of sides 1, 2, ..., n: definitions

Cubes may be rotated and placed anywhere in space, and the sides of the box may be real numbers.
-/

namespace CubeBox

open Set

/-- Euclidean 3-space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The solid box `[0,a] × [0,b] × [0,c]`. -/
def box (a b c : ℝ) : Set E3 :=
  {x | (0 ≤ x 0 ∧ x 0 ≤ a) ∧ (0 ≤ x 1 ∧ x 1 ≤ b) ∧ (0 ≤ x 2 ∧ x 2 ≤ c)}

/-- A cube of side `s`: any congruent copy of `[0,s]³`, possibly rotated. -/
def IsCube (s : ℝ) (K : Set E3) : Prop := ∃ f : E3 ≃ᵢ E3, K = f '' box s s s

/-- `k` cubes of each of the sides 1, 2, ..., `n` fill the box `[0,a] × [0,b] × [0,c]`:
their union is the box, and no two of them overlap (their interiors are disjoint).
`K j i` is the `i`-th cube of side `j + 1`. -/
def Fills (n k : ℕ) (a b c : ℝ) : Prop :=
  ∃ K : Fin n → Fin k → Set E3,
    (∀ (j : Fin n) (i : Fin k), IsCube (((j : ℕ) : ℝ) + 1) (K j i)) ∧
    (⋃ j, ⋃ i, K j i) = box a b c ∧
    ∀ j i j' i', (j, i) ≠ (j', i') → Disjoint (interior (K j i)) (interior (K j' i'))

end CubeBox
