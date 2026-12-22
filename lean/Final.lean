import Transfer
import Four
import Five

/-!
# Main theorems: c(1,4) = 24 and c(1,5) ≥ 18
-/

namespace CubeBox

open Set

/-- Lowest corners of the 24 cubes of each size in the box `8 × 12 × 25`. The first index is the side minus 1. -/
def posX (i : Fin 4 × Fin 24) : ℕ :=
  ![6 + (i.2 : ℕ) % 2, 6, 3 * ((i.2 : ℕ) % 2), 4 * ((i.2 : ℕ) % 2)] i.1

@[inherit_doc posX]
def posY (i : Fin 4 × Fin 24) : ℕ :=
  ![(i.2 : ℕ) / 2, 2 * ((i.2 : ℕ) % 6), 3 * ((i.2 : ℕ) / 2 % 4), 4 * ((i.2 : ℕ) / 2 % 3)] i.1

@[inherit_doc posX]
def posZ (i : Fin 4 × Fin 24) : ℕ :=
  ![24, 16 + 2 * ((i.2 : ℕ) / 6), 16 + 3 * ((i.2 : ℕ) / 8), 4 * ((i.2 : ℕ) / 6)] i.1

/-- The tiling of `8 × 12 × 25` with 24 cubes of each size. -/
def tiling24 : GridTiling 4 8 12 25 24 where
  X := posX
  Y := posY
  Z := posZ
  hX := by decide
  hY := by decide
  hZ := by decide
  cover := by
    intro x hx y hy z hz
    have huniq : ∀ i i' : Fin 4 × Fin 24,
        ((posX i ≤ x ∧ x < posX i + (i.1 + 1)) ∧ (posY i ≤ y ∧ y < posY i + (i.1 + 1)) ∧
          (posZ i ≤ z ∧ z < posZ i + (i.1 + 1))) →
        ((posX i' ≤ x ∧ x < posX i' + (i'.1 + 1)) ∧ (posY i' ≤ y ∧ y < posY i' + (i'.1 + 1)) ∧
          (posZ i' ≤ z ∧ z < posZ i' + (i'.1 + 1))) → i = i' := by
      rintro ⟨j, i, hi⟩ ⟨j', i', hi'⟩ h h'
      fin_cases j <;> fin_cases j' <;> simp [posX, posY, posZ] at h h' ⊢ <;> omega
    have hex : ∃ i : Fin 4 × Fin 24,
        (posX i ≤ x ∧ x < posX i + (i.1 + 1)) ∧ (posY i ≤ y ∧ y < posY i + (i.1 + 1)) ∧
          (posZ i ≤ z ∧ z < posZ i + (i.1 + 1)) := by
      by_cases h1 : z < 16
      · refine ⟨(3, ⟨x / 4 + 2 * (y / 4) + 6 * (z / 4), by omega⟩), ?_⟩
        simp [posX, posY, posZ]; omega
      by_cases h2 : x < 6
      · refine ⟨(2, ⟨x / 3 + 2 * (y / 3) + 8 * ((z - 16) / 3), by omega⟩), ?_⟩
        simp [posX, posY, posZ]; omega
      by_cases h3 : z < 24
      · refine ⟨(1, ⟨y / 2 + 6 * ((z - 16) / 2), by omega⟩), ?_⟩
        simp [posX, posY, posZ]; omega
      · refine ⟨(0, ⟨x - 6 + 2 * y, by omega⟩), ?_⟩
        simp [posX, posY, posZ]; omega
    obtain ⟨i, hi⟩ := hex
    exact ⟨i, hi, fun j hj => huniq j i hj hi⟩

/-- 24 cubes of each size fill the box `8 × 12 × 25`. -/
theorem fills_24 : Fills 4 24 8 12 25 := by
  have := tiling24.fills (by norm_num) (by norm_num) (by norm_num)
  exact_mod_cast this

/-- At least 24 cubes of each size are needed, for any box with real sides and any positions of the cubes. -/
theorem lower_bound {k : ℕ} (hk : 0 < k) {a b c : ℝ} (h : Fills 4 k a b c) : 24 ≤ k := by
  obtain ⟨θ, -, -, -, ⟨T⟩⟩ := h.exists_grid (by norm_num) hk le_rfl one_pos le_rfl
  exact (T.bound hk).1

/-- **Main theorem.** The smallest number `k` such that `k` cubes of each of the sides 1, 2, 3, 4
fill some rectangular box is 24. -/
theorem main : IsLeast {k : ℕ | 0 < k ∧ ∃ a b c : ℝ, Fills 4 k a b c} 24 :=
  ⟨⟨by norm_num, 8, 12, 25, fills_24⟩, fun _ ⟨hk, _, _, _, h⟩ => lower_bound hk h⟩

/-- If `⌊r - θ⌋ + 1` is always 8, 12 or 25, then `r` itself is. -/
theorem side_eq {r : ℝ} (hr : 1 ≤ r)
    (H : ∀ p q : ℝ, 0 ≤ p → p < q → q ≤ 1 → ∃ θ, p < θ ∧ θ < q ∧
      (⌊r - θ⌋₊ + 1 = 8 ∨ ⌊r - θ⌋₊ + 1 = 12 ∨ ⌊r - θ⌋₊ + 1 = 25)) :
    ∃ n : ℕ, 0 < n ∧ r = n := by
  have hn1 : 1 ≤ ⌊r⌋₊ := Nat.le_floor (by exact_mod_cast hr)
  have hle : (⌊r⌋₊ : ℝ) ≤ r := Nat.floor_le (by linarith)
  have hlt : r < ⌊r⌋₊ + 1 := Nat.lt_floor_add_one r
  rcases hle.eq_or_lt with h | h
  · exact ⟨_, hn1, h.symm⟩
  · exfalso
    obtain ⟨θ, h1, h2, h3⟩ := H 0 (r - ⌊r⌋₊) le_rfl (by linarith) (by linarith)
    obtain ⟨η, k1, k2, k3⟩ := H (r - ⌊r⌋₊) 1 (by linarith) (by linarith) le_rfl
    have e1 : ⌊r - θ⌋₊ = ⌊r⌋₊ := by
      rw [Nat.floor_eq_iff (by linarith)]; constructor <;> linarith
    have e2 : ⌊r - η⌋₊ = ⌊r⌋₊ - 1 := by
      rw [Nat.floor_eq_iff (by linarith), Nat.cast_sub hn1]; push_cast; constructor <;> linarith
    omega

/-- **Uniqueness of the box.** With 24 cubes of each size, the box must be `8 × 12 × 25`. -/
theorem box_unique {a b c : ℝ} (h : Fills 4 24 a b c) : ({a, b, c} : Multiset ℝ) = {8, 12, 25} := by
  have H : ∀ p q : ℝ, 0 ≤ p → p < q → q ≤ 1 → ∃ θ, p < θ ∧ θ < q ∧ (1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c) ∧
      ({⌊a - θ⌋₊ + 1, ⌊b - θ⌋₊ + 1, ⌊c - θ⌋₊ + 1} : Multiset ℕ) = {8, 12, 25} := by
    intro p q hp hpq hq
    obtain ⟨θ, h1, h2, h3, ⟨T⟩⟩ := h.exists_grid (by norm_num) (by norm_num) hp hpq hq
    exact ⟨θ, h1, h2, h3, (T.bound (by norm_num)).2 rfl⟩
  have mem : ∀ {x y z w : ℕ}, ({x, y, z} : Multiset ℕ) = {8, 12, 25} →
      w ∈ ({x, y, z} : Multiset ℕ) → w = 8 ∨ w = 12 ∨ w = 25 := by
    intro x y z w he hw; rw [he] at hw; simpa using hw
  obtain ⟨θ, h1, h2, ⟨ha, hb, hc⟩, h4⟩ := H 0 1 le_rfl one_pos le_rfl
  obtain ⟨A, hA, rfl⟩ := side_eq ha fun p q hp hpq hq => by
    obtain ⟨θ, h1, h2, -, h4⟩ := H p q hp hpq hq
    exact ⟨θ, h1, h2, mem h4 (by simp)⟩
  obtain ⟨B, hB, rfl⟩ := side_eq hb fun p q hp hpq hq => by
    obtain ⟨θ, h1, h2, -, h4⟩ := H p q hp hpq hq
    exact ⟨θ, h1, h2, mem h4 (by simp)⟩
  obtain ⟨C, hC, rfl⟩ := side_eq hc fun p q hp hpq hq => by
    obtain ⟨θ, h1, h2, -, h4⟩ := H p q hp hpq hq
    exact ⟨θ, h1, h2, mem h4 (by simp)⟩
  have e : ∀ {N : ℕ}, 0 < N → ⌊(N : ℝ) - θ⌋₊ + 1 = N := by
    intro N hN
    have h1N : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have : ⌊(N : ℝ) - θ⌋₊ = N - 1 := by
      rw [Nat.floor_eq_iff (by linarith), Nat.cast_sub hN]; push_cast; constructor <;> linarith
    omega
  rw [e hA, e hB, e hC] at h4
  have := congrArg (Multiset.map (Nat.cast : ℕ → ℝ)) h4
  simpa using this

/-- **Sides 1 to 5.** At least 18 cubes of each of the sides 1, 2, 3, 4, 5 are needed to fill a box. -/
theorem lower_bound_five {k : ℕ} (hk : 0 < k) {a b c : ℝ} (h : Fills 5 k a b c) : 18 ≤ k := by
  obtain ⟨θ, -, -, -, ⟨T⟩⟩ := h.exists_grid (by norm_num) hk le_rfl one_pos le_rfl
  exact T.bound₅ hk

end CubeBox

#print axioms CubeBox.main
#print axioms CubeBox.box_unique
#print axioms CubeBox.lower_bound_five
