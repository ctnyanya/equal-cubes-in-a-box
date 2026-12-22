import Grid

/-!
# Sides 1 to 4, integer version: at least 24 cubes of each size
-/

namespace CubeBox

namespace GridTiling

open Finset

variable {A B C k : ℕ}

/-- One cube of each size has volume 1 + 8 + 27 + 64 = 100. -/
theorem volume₄ (T : GridTiling 4 A B C k) : A * B * C = 100 * k := by
  rw [T.volume, show ∑ j : Fin 4, ((j : ℕ) + 1) ^ 3 = 100 from by decide, mul_comm]

/-- No side has length 4, 5, 6, 7 or 10. -/
theorem side_ne (T : GridTiling 4 A B C k) (hk : 0 < k) :
    A ≠ 4 ∧ A ≠ 5 ∧ A ≠ 6 ∧ A ≠ 7 ∧ A ≠ 10 := by
  have hv := T.volume₄
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl
  · have h := T.weight₁ (wt₁ [0, 1, 1, 0]) ![0, 1, 2, 2] (by decide)
    have e1 : ∑ j : Fin 4, ((j : ℕ) + 1) ^ 2 * (![0, 1, 2, 2] : Fin 4 → ℕ) j = 54 := by decide
    have e2 : ∑ x ∈ range 4, wt₁ [0, 1, 1, 0] x = 2 := by decide
    rw [e1, e2] at h; rw [mul_assoc] at hv; omega
  · have h := T.weight₁ (wt₁ [0, 1, 1, 1, 0]) ![0, 1, 2, 3] (by decide)
    have e1 : ∑ j : Fin 4, ((j : ℕ) + 1) ^ 2 * (![0, 1, 2, 3] : Fin 4 → ℕ) j = 70 := by decide
    have e2 : ∑ x ∈ range 5, wt₁ [0, 1, 1, 1, 0] x = 3 := by decide
    rw [e1, e2] at h; rw [mul_assoc] at hv; omega
  · have h := T.weight₁ (wt₁ [0, 0, 1, 1, 0, 0]) ![0, 0, 1, 2] (by decide)
    have e1 : ∑ j : Fin 4, ((j : ℕ) + 1) ^ 2 * (![0, 0, 1, 2] : Fin 4 → ℕ) j = 41 := by decide
    have e2 : ∑ x ∈ range 6, wt₁ [0, 0, 1, 1, 0, 0] x = 2 := by decide
    rw [e1, e2] at h; rw [mul_assoc] at hv; omega
  · have h := T.weight₁ (wt₁ [0, 0, 0, 1, 0, 0, 0]) ![0, 0, 0, 1] (by decide)
    have e1 : ∑ j : Fin 4, ((j : ℕ) + 1) ^ 2 * (![0, 0, 0, 1] : Fin 4 → ℕ) j = 16 := by decide
    have e2 : ∑ x ∈ range 7, wt₁ [0, 0, 0, 1, 0, 0, 0] x = 1 := by decide
    rw [e1, e2] at h; rw [mul_assoc] at hv; omega
  · have h := T.weight₁ (wt₁ [0, 0, 1, 1, 0, 0, 1, 1, 0, 0]) ![0, 0, 1, 2] (by decide)
    have e1 : ∑ j : Fin 4, ((j : ℕ) + 1) ^ 2 * (![0, 0, 1, 2] : Fin 4 → ℕ) j = 41 := by decide
    have e2 : ∑ x ∈ range 10, wt₁ [0, 0, 1, 1, 0, 0, 1, 1, 0, 0] x = 4 := by decide
    rw [e1, e2] at h; rw [mul_assoc] at hv; omega

/-- Weights for the `8 × 8` cross-section. -/
def w88 : List (List ℕ) :=
  [[], [], [0, 0, 1, 0, 0, 1, 0, 0], [], [], [0, 0, 1, 0, 0, 1, 0, 0], [], []]

/-- Weights for the `8 × 9` cross-section. -/
def w89 : List (List ℕ) :=
  [[], [], [0, 1, 1, 1, 0, 1, 1, 1, 0], [], [], [0, 1, 1, 1, 0, 1, 1, 1, 0], [], []]

/-- Weights for the `8 × 11` cross-section. -/
def w811 : List (List ℕ) :=
  [[], [], [0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0], [], [], [0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0], [], []]

/-- Weights for the `8 × 15` cross-section. -/
def w815 : List (List ℕ) :=
  let r := [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0]
  let s := [2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2]
  [r, r, s, r, r, s, r, r]

/-- If one side is 8, no other side is 8, 9, 11 or 15. -/
theorem second_side_ne (T : GridTiling 4 8 B C k) (hk : 0 < k) :
    B ≠ 8 ∧ B ≠ 9 ∧ B ≠ 11 ∧ B ≠ 15 := by
  have hv := T.volume₄
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl
  · have h := T.weight₂ (wt₂ w88) ![0, 0, 1, 1] (by decide +kernel)
    have e1 : ∑ j : Fin 4, ((j : ℕ) + 1) * (![0, 0, 1, 1] : Fin 4 → ℕ) j = 7 := by decide
    have e2 : ∑ x ∈ range 8, ∑ y ∈ range 8, wt₂ w88 x y = 4 := by decide +kernel
    rw [e1, e2] at h; omega
  · have h := T.weight₂ (wt₂ w89) ![0, 0, 2, 3] (by decide +kernel)
    have e1 : ∑ j : Fin 4, ((j : ℕ) + 1) * (![0, 0, 2, 3] : Fin 4 → ℕ) j = 18 := by decide
    have e2 : ∑ x ∈ range 8, ∑ y ∈ range 9, wt₂ w89 x y = 12 := by decide +kernel
    rw [e1, e2] at h; omega
  · have h := T.weight₂ (wt₂ w811) ![0, 0, 1, 1] (by decide +kernel)
    have e1 : ∑ j : Fin 4, ((j : ℕ) + 1) * (![0, 0, 1, 1] : Fin 4 → ℕ) j = 7 := by decide
    have e2 : ∑ x ∈ range 8, ∑ y ∈ range 11, wt₂ w811 x y = 6 := by decide +kernel
    rw [e1, e2] at h; omega
  · have h := T.weight₂ (wt₂ w815) ![0, 2, 6, 10] (by decide +kernel)
    have e1 : ∑ j : Fin 4, ((j : ℕ) + 1) * (![0, 2, 6, 10] : Fin 4 → ℕ) j = 62 := by decide
    have e2 : ∑ x ∈ range 8, ∑ y ∈ range 15, wt₂ w815 x y = 74 := by decide +kernel
    rw [e1, e2] at h; omega

/-- With the sides in increasing order: at least 24 cubes of each size, and for 24 only one box. -/
theorem sorted_bound (T : GridTiling 4 A B C k) (hk : 0 < k) (h1 : A ≤ B) (h2 : B ≤ C) :
    24 ≤ k ∧ (k = 24 → A = 8 ∧ B = 12 ∧ C = 25) := by
  have hv := T.volume₄
  have hA := T.side_ne hk
  have hB := T.swap₁.side_ne hk
  have hC := T.swap₂.swap₁.side_ne hk
  have hA4 : 4 ≤ A := T.le_side hk (by norm_num)
  have hAB : A = 8 → B ≠ 8 ∧ B ≠ 9 ∧ B ≠ 11 ∧ B ≠ 15 := by rintro rfl; exact T.second_side_ne hk
  have hAC : A = 8 → C ≠ 8 ∧ C ≠ 9 ∧ C ≠ 11 ∧ C ≠ 15 := by
    rintro rfl; exact T.swap₂.second_side_ne hk
  by_cases h24 : 24 < k
  · exact ⟨h24.le, fun h => absurd h (by omega)⟩
  have hA8 : 8 ≤ A := by omega
  have hvol : A * B * C ≤ 2400 := by omega
  have hA13 : A ≤ 13 := by
    by_contra h
    have : 14 * 14 * 14 ≤ A * B * C := Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
    omega
  have hB17 : B ≤ 17 := by
    by_contra h
    have : 8 * 18 * 18 ≤ A * B * C := Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
    omega
  have hB8 : 8 ≤ B := by omega
  clear hvol
  interval_cases A <;> interval_cases B <;> omega

/-- **Integer version of the main theorem.** -/
theorem bound (T : GridTiling 4 A B C k) (hk : 0 < k) :
    24 ≤ k ∧ (k = 24 → ({A, B, C} : Multiset ℕ) = {8, 12, 25}) := by
  rcases le_total A B with h1 | h1 <;> rcases le_total B C with h2 | h2 <;>
    rcases le_total A C with h3 | h3
  · have := T.sorted_bound hk h1 h2
    exact ⟨this.1, fun h => by obtain ⟨rfl, rfl, rfl⟩ := this.2 h; decide⟩
  · have := T.sorted_bound hk h1 h2
    exact ⟨this.1, fun h => by obtain ⟨rfl, rfl, rfl⟩ := this.2 h; decide⟩
  · have := T.swap₂.sorted_bound hk h3 h2
    exact ⟨this.1, fun h => by obtain ⟨rfl, rfl, rfl⟩ := this.2 h; decide⟩
  · have := T.swap₂.swap₁.sorted_bound hk h3 h1
    exact ⟨this.1, fun h => by obtain ⟨rfl, rfl, rfl⟩ := this.2 h; decide⟩
  · have := T.swap₁.sorted_bound hk h1 h3
    exact ⟨this.1, fun h => by obtain ⟨rfl, rfl, rfl⟩ := this.2 h; decide⟩
  · have := T.swap₁.swap₂.sorted_bound hk h2 h3
    exact ⟨this.1, fun h => by obtain ⟨rfl, rfl, rfl⟩ := this.2 h; decide⟩
  · have := T.swap₁.swap₂.swap₁.sorted_bound hk h2 h1
    exact ⟨this.1, fun h => by obtain ⟨rfl, rfl, rfl⟩ := this.2 h; decide⟩
  · have := T.swap₁.swap₂.swap₁.sorted_bound hk h2 h1
    exact ⟨this.1, fun h => by obtain ⟨rfl, rfl, rfl⟩ := this.2 h; decide⟩

end GridTiling

end CubeBox
