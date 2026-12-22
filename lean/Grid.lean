import Defs

/-!
# The integer version

Cubes on the integer grid. Every impossible box is excluded by a weight argument: give each cell a weight;
the cubes cover at least a certain weight, and this is more than the whole box has.
-/

namespace CubeBox

open Finset

/-- A tiling of the `A × B × C` grid by `k` cubes of each of the sides 1, 2, ..., `n`.
The index `(j, i)` stands for the `i`-th cube of side `j + 1`; `X, Y, Z` give its lowest corner. -/
structure GridTiling (n A B C k : ℕ) where
  X : Fin n × Fin k → ℕ
  Y : Fin n × Fin k → ℕ
  Z : Fin n × Fin k → ℕ
  hX : ∀ i, X i + (i.1 + 1) ≤ A
  hY : ∀ i, Y i + (i.1 + 1) ≤ B
  hZ : ∀ i, Z i + (i.1 + 1) ≤ C
  cover : ∀ x < A, ∀ y < B, ∀ z < C, ∃! i : Fin n × Fin k,
    (X i ≤ x ∧ x < X i + (i.1 + 1)) ∧ (Y i ≤ y ∧ y < Y i + (i.1 + 1)) ∧
      (Z i ≤ z ∧ z < Z i + (i.1 + 1))

namespace GridTiling

variable {n A B C k : ℕ}

/-- Exchange the first two axes. -/
def swap₁ (T : GridTiling n A B C k) : GridTiling n B A C k where
  X := T.Y
  Y := T.X
  Z := T.Z
  hX := T.hY
  hY := T.hX
  hZ := T.hZ
  cover x hx y hy z hz := by
    obtain ⟨i, hi, hu⟩ := T.cover y hy x hx z hz
    exact ⟨i, ⟨hi.2.1, hi.1, hi.2.2⟩, fun j hj => hu j ⟨hj.2.1, hj.1, hj.2.2⟩⟩

/-- Exchange the last two axes. -/
def swap₂ (T : GridTiling n A B C k) : GridTiling n A C B k where
  X := T.X
  Y := T.Z
  Z := T.Y
  hX := T.hX
  hY := T.hZ
  hZ := T.hY
  cover x hx y hy z hz := by
    obtain ⟨i, hi, hu⟩ := T.cover x hx z hz y hy
    exact ⟨i, ⟨hi.1, hi.2.2, hi.2.1⟩, fun j hj => hu j ⟨hj.1, hj.2.2, hj.2.1⟩⟩

/-- Summing over the box is the same as summing over the cubes. -/
theorem sum_eq (T : GridTiling n A B C k) (w : ℕ → ℕ → ℕ → ℕ) :
    ∑ x ∈ range A, ∑ y ∈ range B, ∑ z ∈ range C, w x y z =
      ∑ j : Fin n, ∑ i : Fin k, ∑ x ∈ Ico (T.X (j, i)) (T.X (j, i) + (j + 1)),
        ∑ y ∈ Ico (T.Y (j, i)) (T.Y (j, i) + (j + 1)),
          ∑ z ∈ Ico (T.Z (j, i)) (T.Z (j, i) + (j + 1)), w x y z := by
  classical
  let cube : Fin n × Fin k → Finset (ℕ × ℕ × ℕ) := fun i =>
    Ico (T.X i) (T.X i + (i.1 + 1)) ×ˢ Ico (T.Y i) (T.Y i + (i.1 + 1)) ×ˢ
      Ico (T.Z i) (T.Z i + (i.1 + 1))
  have hmem : ∀ i p, p ∈ cube i ↔ (T.X i ≤ p.1 ∧ p.1 < T.X i + (i.1 + 1)) ∧
      (T.Y i ≤ p.2.1 ∧ p.2.1 < T.Y i + (i.1 + 1)) ∧
      (T.Z i ≤ p.2.2 ∧ p.2.2 < T.Z i + (i.1 + 1)) := by
    intro i p; simp [cube, mem_product]
  have hbox : range A ×ˢ range B ×ˢ range C = univ.biUnion cube := by
    ext p
    simp only [mem_product, mem_range, mem_biUnion, mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨i, hi, -⟩ := T.cover _ h1 _ h2 _ h3
      exact ⟨i, (hmem i p).2 hi⟩
    · rintro ⟨i, hi⟩
      have := (hmem i p).1 hi
      have h1 := T.hX i; have h2 := T.hY i; have h3 := T.hZ i
      omega
  have hdisj : ∀ i ∈ (univ : Finset (Fin n × Fin k)), ∀ j ∈ (univ : Finset (Fin n × Fin k)),
      i ≠ j → Disjoint (cube i) (cube j) := by
    intro i _ j _ hij
    rw [Finset.disjoint_left]
    intro p hi hj
    have hb : p ∈ range A ×ˢ range B ×ˢ range C := by
      rw [hbox]; exact mem_biUnion.2 ⟨i, mem_univ _, hi⟩
    simp only [mem_product, mem_range] at hb
    obtain ⟨l, -, hu⟩ := T.cover _ hb.1 _ hb.2.1 _ hb.2.2
    exact hij ((hu i ((hmem i p).1 hi)).trans (hu j ((hmem j p).1 hj)).symm)
  have key := Finset.sum_biUnion (f := fun p : ℕ × ℕ × ℕ => w p.1 p.2.1 p.2.2) hdisj
  rw [← hbox] at key
  simp only [cube, sum_product, Fintype.sum_prod_type] at key
  exact key

/-- **The weight argument.** If a cube of side `j + 1` covers weight at least `m j` in every position, then
`k` cubes of each size need at least `k * ∑ m j`, so this is at most the total weight of the box. -/
theorem weight (T : GridTiling n A B C k) (w : ℕ → ℕ → ℕ → ℕ) (m : Fin n → ℕ)
    (hm : ∀ j : Fin n, ∀ p < A - j, ∀ q < B - j, ∀ r < C - j,
      m j ≤ ∑ x ∈ Ico p (p + (j + 1)), ∑ y ∈ Ico q (q + (j + 1)), ∑ z ∈ Ico r (r + (j + 1)), w x y z) :
    k * ∑ j : Fin n, m j ≤ ∑ x ∈ range A, ∑ y ∈ range B, ∑ z ∈ range C, w x y z := by
  rw [T.sum_eq w]
  calc k * ∑ j : Fin n, m j = ∑ j : Fin n, ∑ _i : Fin k, m j := by simp [mul_sum]
    _ ≤ _ := by
        refine sum_le_sum fun j _ => sum_le_sum fun i _ => hm j _ ?_ _ ?_ _ ?_
        · have := T.hX (j, i); simp only at this; omega
        · have := T.hY (j, i); simp only at this; omega
        · have := T.hZ (j, i); simp only at this; omega

/-- Product weights `p x * q y * r z`. -/
theorem weight₃ (T : GridTiling n A B C k) (p q r : ℕ → ℕ) (mp mq mr : Fin n → ℕ)
    (hp : ∀ j : Fin n, ∀ t < A - j, mp j ≤ ∑ x ∈ Ico t (t + (j + 1)), p x)
    (hq : ∀ j : Fin n, ∀ t < B - j, mq j ≤ ∑ x ∈ Ico t (t + (j + 1)), q x)
    (hr : ∀ j : Fin n, ∀ t < C - j, mr j ≤ ∑ x ∈ Ico t (t + (j + 1)), r x) :
    k * ∑ j : Fin n, mp j * mq j * mr j ≤
      (∑ x ∈ range A, p x) * (∑ x ∈ range B, q x) * ∑ x ∈ range C, r x := by
  have h := T.weight (fun x y z => p x * q y * r z) (fun j => mp j * mq j * mr j) (by
    intro j a ha b hb c hc
    simp only [← mul_sum, ← sum_mul]
    exact Nat.mul_le_mul (Nat.mul_le_mul (hp j a ha) (hq j b hb)) (hr j c hc))
  simpa only [← mul_sum, ← sum_mul] using h

/-- Weights depending on two coordinates. -/
theorem weight₂ (T : GridTiling n A B C k) (w : ℕ → ℕ → ℕ) (m : Fin n → ℕ)
    (hm : ∀ j : Fin n, ∀ p < A - j, ∀ q < B - j,
      m j ≤ ∑ x ∈ Ico p (p + (j + 1)), ∑ y ∈ Ico q (q + (j + 1)), w x y) :
    k * ∑ j : Fin n, (j + 1) * m j ≤ C * ∑ x ∈ range A, ∑ y ∈ range B, w x y := by
  have h := T.weight (fun x y _ => w x y) (fun j => (j + 1) * m j) (by
    intro j p hp q hq r _
    simp only [sum_const, Nat.card_Ico, smul_eq_mul, Nat.add_sub_cancel_left, ← mul_sum]
    exact Nat.mul_le_mul_left _ (hm j p hp q hq))
  simpa only [sum_const, card_range, smul_eq_mul, ← mul_sum] using h

/-- Weights depending on one coordinate. -/
theorem weight₁ (T : GridTiling n A B C k) (w : ℕ → ℕ) (m : Fin n → ℕ)
    (hm : ∀ j : Fin n, ∀ p < A - j, m j ≤ ∑ x ∈ Ico p (p + (j + 1)), w x) :
    k * ∑ j : Fin n, (j + 1) ^ 2 * m j ≤ B * C * ∑ x ∈ range A, w x := by
  have h := T.weight₂ (fun x _ => w x) (fun j => (j + 1) * m j) (by
    intro j p hp q _
    simp only [sum_const, Nat.card_Ico, smul_eq_mul, Nat.add_sub_cancel_left, ← mul_sum]
    exact Nat.mul_le_mul_left _ (hm j p hp))
  simp only [sum_const, card_range, smul_eq_mul, ← mul_sum] at h
  calc _ = k * ∑ j : Fin n, ((j : ℕ) + 1) * (((j : ℕ) + 1) * m j) := by
        congr 1; exact sum_congr rfl fun j _ => by ring
    _ ≤ _ := h
    _ = _ := by ring

/-- The volume of the box. -/
theorem volume (T : GridTiling n A B C k) : A * B * C = k * ∑ j : Fin n, ((j : ℕ) + 1) ^ 3 := by
  have h := T.sum_eq (fun _ _ _ => 1)
  simp only [sum_const, card_range, Nat.card_Ico, smul_eq_mul, Nat.add_sub_cancel_left, mul_one,
    card_univ, Fintype.card_fin, ← mul_sum] at h
  calc A * B * C = A * (B * C) := by ring
    _ = _ := h
    _ = _ := by congr 1; exact sum_congr rfl fun j _ => by ring

/-- The largest cube fits into the box. -/
theorem le_side (T : GridTiling n A B C k) (hk : 0 < k) (hn : 0 < n) : n ≤ A := by
  have := T.hX (⟨n - 1, by omega⟩, ⟨0, hk⟩); simp only at this; omega

/-- Read a weight from a list (0 outside). -/
def wt₁ (l : List ℕ) (x : ℕ) : ℕ := l.getD x 0

/-- Read a weight from a table (0 outside). -/
def wt₂ (l : List (List ℕ)) (x y : ℕ) : ℕ := (l.getD x []).getD y 0

end GridTiling

end CubeBox
