import Grid

/-!
# Sides 1 to 5, integer version: at least 18 cubes of each size
-/

namespace CubeBox

namespace GridTiling

open Finset

variable {A B C k : ℕ}

/-- One cube of each size has volume 1 + 8 + 27 + 64 + 125 = 225. -/
theorem volume₅ (T : GridTiling 5 A B C k) : A * B * C = 225 * k := by
  rw [T.volume, show ∑ j : Fin 5, ((j : ℕ) + 1) ^ 3 = 225 from by decide, mul_comm]

/-- No side has length 5 to 12 or 16. -/
theorem side_ne₅ (T : GridTiling 5 A B C k) (hk : 0 < k) :
    A ≠ 5 ∧ A ≠ 6 ∧ A ≠ 7 ∧ A ≠ 8 ∧ A ≠ 9 ∧ A ≠ 10 ∧ A ≠ 11 ∧ A ≠ 12 ∧ A ≠ 16 := by
  have hv := T.volume₅
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl
  · have h := T.weight₁ (wt₁ [0, 0, 1, 0, 0]) ![0, 0, 1, 1, 1] (by decide)
    have e1 : ∑ j : Fin 5, ((j : ℕ) + 1) ^ 2 * (![0, 0, 1, 1, 1] : Fin 5 → ℕ) j = 50 := by decide
    have e2 : ∑ x ∈ range 5, wt₁ [0, 0, 1, 0, 0] x = 1 := by decide
    rw [e1, e2] at h; rw [mul_assoc] at hv; omega
  · have h := T.weight₁ (wt₁ [0, 0, 1, 1, 0, 0]) ![0, 0, 1, 2, 2] (by decide)
    have e1 : ∑ j : Fin 5, ((j : ℕ) + 1) ^ 2 * (![0, 0, 1, 2, 2] : Fin 5 → ℕ) j = 91 := by decide
    have e2 : ∑ x ∈ range 6, wt₁ [0, 0, 1, 1, 0, 0] x = 2 := by decide
    rw [e1, e2] at h; rw [mul_assoc] at hv; omega
  · have h := T.weight₁ (wt₁ [0, 0, 0, 1, 0, 0, 0]) ![0, 0, 0, 1, 1] (by decide)
    have e1 : ∑ j : Fin 5, ((j : ℕ) + 1) ^ 2 * (![0, 0, 0, 1, 1] : Fin 5 → ℕ) j = 41 := by decide
    have e2 : ∑ x ∈ range 7, wt₁ [0, 0, 0, 1, 0, 0, 0] x = 1 := by decide
    rw [e1, e2] at h; rw [mul_assoc] at hv; omega
  · have h := T.weight₁ (wt₁ [0, 0, 0, 1, 1, 0, 0, 0]) ![0, 0, 0, 1, 2] (by decide)
    have e1 : ∑ j : Fin 5, ((j : ℕ) + 1) ^ 2 * (![0, 0, 0, 1, 2] : Fin 5 → ℕ) j = 66 := by decide
    have e2 : ∑ x ∈ range 8, wt₁ [0, 0, 0, 1, 1, 0, 0, 0] x = 2 := by decide
    rw [e1, e2] at h; rw [mul_assoc] at hv; omega
  · have h := T.weight₁ (wt₁ [0, 1, 1, 0, 2, 0, 1, 1, 0]) ![0, 1, 2, 2, 4] (by decide)
    have e1 : ∑ j : Fin 5, ((j : ℕ) + 1) ^ 2 * (![0, 1, 2, 2, 4] : Fin 5 → ℕ) j = 154 := by decide
    have e2 : ∑ x ∈ range 9, wt₁ [0, 1, 1, 0, 2, 0, 1, 1, 0] x = 6 := by decide
    rw [e1, e2] at h; rw [mul_assoc] at hv; omega
  · have h := T.weight₁ (wt₁ [0, 0, 1, 1, 0, 0, 1, 1, 0, 0]) ![0, 0, 1, 2, 2] (by decide)
    have e1 : ∑ j : Fin 5, ((j : ℕ) + 1) ^ 2 * (![0, 0, 1, 2, 2] : Fin 5 → ℕ) j = 91 := by decide
    have e2 : ∑ x ∈ range 10, wt₁ [0, 0, 1, 1, 0, 0, 1, 1, 0, 0] x = 4 := by decide
    rw [e1, e2] at h; rw [mul_assoc] at hv; omega
  · have h := T.weight₁ (wt₁ [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0]) ![0, 0, 0, 1, 1] (by decide)
    have e1 : ∑ j : Fin 5, ((j : ℕ) + 1) ^ 2 * (![0, 0, 0, 1, 1] : Fin 5 → ℕ) j = 41 := by decide
    have e2 : ∑ x ∈ range 11, wt₁ [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0] x = 2 := by decide
    rw [e1, e2] at h; rw [mul_assoc] at hv; omega
  · have h := T.weight₁ (wt₁ [0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0]) ![0, 0, 1, 2, 3] (by decide)
    have e1 : ∑ j : Fin 5, ((j : ℕ) + 1) ^ 2 * (![0, 0, 1, 2, 3] : Fin 5 → ℕ) j = 116 := by decide
    have e2 : ∑ x ∈ range 12, wt₁ [0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0] x = 6 := by decide
    rw [e1, e2] at h; rw [mul_assoc] at hv; omega
  · have h := T.weight₁ (wt₁ [0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0]) ![0, 1, 2, 3, 4] (by decide)
    have e1 : ∑ j : Fin 5, ((j : ℕ) + 1) ^ 2 * (![0, 1, 2, 3, 4] : Fin 5 → ℕ) j = 170 := by decide
    have e2 : ∑ x ∈ range 16, wt₁ [0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0] x = 12 := by decide
    rw [e1, e2] at h; rw [mul_assoc] at hv; omega

/-- The box `13 × 15 × 15` is impossible: at least 65 marks are needed, but there are only 63. -/
theorem no_13_15_15 (T : GridTiling 5 13 15 15 k) : False := by
  have hv := T.volume₅
  have h := T.weight₃ (wt₁ [0, 0, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 0]) (wt₁ [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0])
    (wt₁ [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0]) ![0, 0, 1, 2, 3] ![0, 0, 0, 1, 1] ![0, 0, 0, 1, 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e1 : ∑ j : Fin 5, (![0, 0, 1, 2, 3] : Fin 5 → ℕ) j * (![0, 0, 0, 1, 1] : Fin 5 → ℕ) j *
      (![0, 0, 0, 1, 1] : Fin 5 → ℕ) j = 5 := by decide
  have e2 : (∑ x ∈ range 13, wt₁ [0, 0, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 0] x) *
      (∑ x ∈ range 15, wt₁ [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0] x) *
      ∑ x ∈ range 15, wt₁ [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0] x = 63 := by
    decide +kernel
  rw [e1, e2] at h
  omega

/-- The box `14 × 15 × 15` is impossible: at least 28 marks are needed, but there are only 27. -/
theorem no_14_15_15 (T : GridTiling 5 14 15 15 k) : False := by
  have hv := T.volume₅
  have h := T.weight₃ (wt₁ [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0]) (wt₁ [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0])
    (wt₁ [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0]) ![0, 0, 0, 1, 1] ![0, 0, 0, 1, 1] ![0, 0, 0, 1, 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e1 : ∑ j : Fin 5, (![0, 0, 0, 1, 1] : Fin 5 → ℕ) j * (![0, 0, 0, 1, 1] : Fin 5 → ℕ) j *
      (![0, 0, 0, 1, 1] : Fin 5 → ℕ) j = 2 := by decide
  have e2 : (∑ x ∈ range 14, wt₁ [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0] x) *
      (∑ x ∈ range 15, wt₁ [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0] x) *
      ∑ x ∈ range 15, wt₁ [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0] x = 27 := by
    decide +kernel
  rw [e1, e2] at h
  omega

/-- The box `15 × 15 × 15` is impossible: at least 30 marks are needed, but there are only 27. -/
theorem no_15_15_15 (T : GridTiling 5 15 15 15 k) : False := by
  have hv := T.volume₅
  have h := T.weight₃ (wt₁ [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0]) (wt₁ [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0])
    (wt₁ [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0]) ![0, 0, 0, 1, 1] ![0, 0, 0, 1, 1] ![0, 0, 0, 1, 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e1 : ∑ j : Fin 5, (![0, 0, 0, 1, 1] : Fin 5 → ℕ) j * (![0, 0, 0, 1, 1] : Fin 5 → ℕ) j *
      (![0, 0, 0, 1, 1] : Fin 5 → ℕ) j = 2 := by decide
  have e2 : (∑ x ∈ range 15, wt₁ [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0] x) *
      (∑ x ∈ range 15, wt₁ [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0] x) *
      ∑ x ∈ range 15, wt₁ [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0] x = 27 := by
    decide +kernel
  rw [e1, e2] at h
  omega

/-- The box `15 × 15 × 17` is impossible: at least 85 marks are needed, but there are only 81. -/
theorem no_15_15_17 (T : GridTiling 5 15 15 17 k) : False := by
  have hv := T.volume₅
  have h := T.weight₃ (wt₁ [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0]) (wt₁ [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0])
    (wt₁ [0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0]) ![0, 0, 0, 1, 1] ![0, 0, 0, 1, 1] ![0, 0, 1, 2, 3]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e1 : ∑ j : Fin 5, (![0, 0, 0, 1, 1] : Fin 5 → ℕ) j * (![0, 0, 0, 1, 1] : Fin 5 → ℕ) j *
      (![0, 0, 1, 2, 3] : Fin 5 → ℕ) j = 5 := by decide
  have e2 : (∑ x ∈ range 15, wt₁ [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0] x) *
      (∑ x ∈ range 15, wt₁ [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0] x) *
      ∑ x ∈ range 17, wt₁ [0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0] x = 81 := by
    decide +kernel
  rw [e1, e2] at h
  omega

/-- With the sides in increasing order: at least 18 cubes of each size. -/
theorem sorted_bound₅ (T : GridTiling 5 A B C k) (hk : 0 < k) (h1 : A ≤ B) (h2 : B ≤ C) : 18 ≤ k := by
  by_contra h18
  have hv := T.volume₅
  have hA := T.side_ne₅ hk
  have hB := T.swap₁.side_ne₅ hk
  have hC := T.swap₂.swap₁.side_ne₅ hk
  have hA5 : 5 ≤ A := T.le_side hk (by norm_num)
  have hA13 : 13 ≤ A := by omega
  have hvol : A * B * C ≤ 3825 := by omega
  have hA15 : A ≤ 15 := by
    by_contra h
    have : 16 * 16 * 16 ≤ A * B * C := Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
    omega
  have hB17 : B ≤ 17 := by
    by_contra h
    have : 13 * 18 * 18 ≤ A * B * C := Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
    omega
  have hC22 : C ≤ 22 := by
    by_contra h
    have : 13 * 13 * 23 ≤ A * B * C := Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
    omega
  have hB13 : 13 ≤ B := by omega
  have hC13 : 13 ≤ C := by omega
  clear hvol
  interval_cases A <;> interval_cases B <;> interval_cases C <;>
    first
    | omega
    | exact T.no_13_15_15
    | exact T.no_14_15_15
    | exact T.no_15_15_15
    | exact T.no_15_15_17

/-- Integer version of the bound for sides 1 to 5. -/
theorem bound₅ (T : GridTiling 5 A B C k) (hk : 0 < k) : 18 ≤ k := by
  rcases le_total A B with h1 | h1 <;> rcases le_total B C with h2 | h2 <;>
    rcases le_total A C with h3 | h3
  · exact T.sorted_bound₅ hk h1 h2
  · exact T.sorted_bound₅ hk h1 h2
  · exact T.swap₂.sorted_bound₅ hk h3 h2
  · exact T.swap₂.swap₁.sorted_bound₅ hk h3 h1
  · exact T.swap₁.sorted_bound₅ hk h1 h3
  · exact T.swap₁.swap₂.sorted_bound₅ hk h2 h3
  · exact T.swap₁.swap₂.swap₁.sorted_bound₅ hk h2 h1
  · exact T.swap₁.swap₂.swap₁.sorted_bound₅ hk h2 h1

end GridTiling

end CubeBox
