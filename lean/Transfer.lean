import Grid
import Straight

/-!
# From real positions to the integer grid

The points of a shifted copy of the integer grid cut a tiling with real coordinates into a tiling of an integer grid.
The shift is chosen so that no grid point lies on the boundary of a cube.
-/

namespace CubeBox

open Set

theorem interior_slab (l : Fin 3 → ℝ) (s : ℝ) :
    interior (slab l s) = {x | ∀ n, l n < x n ∧ x n < l n + s} := by
  apply Subset.antisymm
  · intro x hx n
    have hop : IsOpenMap (EuclideanSpace.proj n : E3 →L[ℝ] ℝ) := by
      refine ContinuousLinearMap.isOpenMap _ fun r => ⟨EuclideanSpace.single n r, by simp⟩
    have hsub : slab l s ⊆ (EuclideanSpace.proj n : E3 →L[ℝ] ℝ) ⁻¹' Icc (l n) (l n + s) :=
      fun y hy => hy n
    have h := interior_mono hsub hx
    rw [← hop.preimage_interior_eq_interior_preimage (EuclideanSpace.proj n : E3 →L[ℝ] ℝ).continuous,
      interior_Icc] at h
    exact h
  · refine interior_maximal (fun x hx n => ⟨(hx n).1.le, (hx n).2.le⟩) ?_
    simp only [ofPred_forall]
    refine isOpen_iInter_of_finite fun n => ?_
    have hc : Continuous fun x : E3 => x n := by fun_prop
    exact (isOpen_lt continuous_const hc).and (isOpen_lt hc continuous_const)

/-- In a filling, all cubes are parallel to the box. -/
theorem Fills.exists_slabs {n k : ℕ} {a b c : ℝ} (h : Fills n k a b c) :
    ∃ l : Fin n × Fin k → Fin 3 → ℝ,
      (⋃ i, slab (l i) ((i.1 : ℕ) + 1)) = box a b c ∧
      ∀ i j, i ≠ j → Disjoint (interior (slab (l i) ((i.1 : ℕ) + 1)))
        (interior (slab (l j) ((j.1 : ℕ) + 1))) := by
  obtain ⟨K, hK, hU, hd⟩ := h
  have hU' : (⋃ i : Fin n × Fin k, K i.1 i.2) = box a b c := by rw [← hU, iUnion_prod']
  have hd' : ∀ i j : Fin n × Fin k, i ≠ j → Disjoint (interior (K i.1 i.2)) (interior (K j.1 j.2)) :=
    fun i j hij => hd _ _ _ _ hij
  choose l hl using all_straight (fun i : Fin n × Fin k => K i.1 i.2) (fun i => ((i.1 : ℕ) : ℝ) + 1)
    (fun i => by positivity) (fun i => hK i.1 i.2) hU' hd'
  refine ⟨l, ?_, ?_⟩
  · rw [← hU']; exact iUnion_congr fun i => (hl i).symm
  · intro i j hij
    have := hd' i j hij
    rwa [hl i, hl j] at this

/-- The grid points `x + θ` in an interval of integer length `s` are `s` consecutive ones. -/
theorem mem_interval_iff {l θ : ℝ} (hl : 0 ≤ l) (h1 : θ < 1) (hgen : ∀ z : ℤ, l ≠ z + θ)
    (s x : ℕ) :
    (l ≤ x + θ ∧ x + θ ≤ l + s) ↔ (⌈l - θ⌉₊ ≤ x ∧ x < ⌈l - θ⌉₊ + s) := by
  refine and_congr ?_ ?_
  · rw [Nat.ceil_le]; constructor <;> intro h <;> linarith
  · rcases lt_or_ge x s with hx | hx
    · have : (x : ℝ) + 1 ≤ s := by exact_mod_cast hx
      exact ⟨fun _ => by omega, fun _ => by linarith⟩
    · obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le hx
      have h2 : s + y < ⌈l - θ⌉₊ + s ↔ (y : ℝ) < l - θ := by
        rw [← Nat.lt_ceil]; omega
      rw [h2]
      push_cast
      constructor
      · intro h
        have := hgen y
        push_cast at this
        exact lt_of_le_of_ne (by linarith) (fun h' => this (by linarith))
      · intro h; linarith

/-- A tiling with real coordinates gives a tiling of an integer grid. -/
theorem grid_of_slabs {n k : ℕ} (hn : 0 < n) (hk : 0 < k) {a b c : ℝ} (l : Fin n × Fin k → Fin 3 → ℝ)
    (hU : (⋃ i, slab (l i) ((i.1 : ℕ) + 1)) = box a b c)
    (hd : ∀ i j, i ≠ j → Disjoint (interior (slab (l i) ((i.1 : ℕ) + 1)))
        (interior (slab (l j) ((j.1 : ℕ) + 1))))
    {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (hgen : ∀ i n (z : ℤ), l i n ≠ z + θ) :
    (1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c) ∧
      Nonempty (GridTiling n (⌊a - θ⌋₊ + 1) (⌊b - θ⌋₊ + 1) (⌊c - θ⌋₊ + 1) k) := by
  have hs : ∀ i : Fin n × Fin k, (0 : ℝ) ≤ (i.1 : ℕ) := fun i => by positivity
  have hsub : ∀ i, slab (l i) ((i.1 : ℕ) + 1) ⊆ box a b c := fun i => by
    rw [← hU]; exact subset_iUnion (fun i => slab (l i) ((i.1 : ℕ) + 1)) i
  have hlow : ∀ i, WithLp.toLp 2 (l i) ∈ box a b c := fun i =>
    hsub i fun n => ⟨le_refl _, by have := hs i; simp only; linarith⟩
  have hhigh : ∀ i, WithLp.toLp 2 (fun n => l i n + ((i.1 : ℕ) + 1)) ∈ box a b c := fun i =>
    hsub i fun n => ⟨by have := hs i; simp only; linarith, le_refl _⟩
  have hl0 : ∀ i n, 0 ≤ l i n := by
    intro i n
    have := hlow i
    fin_cases n
    exacts [this.1.1, this.2.1.1, this.2.2.1]
  have ha' : ∀ i, l i 0 + ((i.1 : ℕ) + 1) ≤ a := fun i => (hhigh i).1.2
  have hb' : ∀ i, l i 1 + ((i.1 : ℕ) + 1) ≤ b := fun i => (hhigh i).2.1.2
  have hc' : ∀ i, l i 2 + ((i.1 : ℕ) + 1) ≤ c := fun i => (hhigh i).2.2.2
  let i₀ : Fin n × Fin k := (⟨0, hn⟩, ⟨0, hk⟩)
  have ha : 1 ≤ a := by have := ha' i₀; have := hs i₀; have := hl0 i₀ 0; linarith
  have hb : 1 ≤ b := by have := hb' i₀; have := hs i₀; have := hl0 i₀ 1; linarith
  have hc : 1 ≤ c := by have := hc' i₀; have := hs i₀; have := hl0 i₀ 2; linarith
  have hiff : ∀ i n (x : ℕ), (l i n ≤ x + θ ∧ x + θ ≤ l i n + ((i.1 : ℕ) + 1)) ↔
      (⌈l i n - θ⌉₊ ≤ x ∧ x < ⌈l i n - θ⌉₊ + (i.1 + 1)) := by
    intro i n x
    have := mem_interval_iff (hl0 i n) h1 (hgen i n) (i.1 + 1) x
    push_cast at this
    exact this
  have hin : ∀ {r : ℝ} i n, l i n + ((i.1 : ℕ) + 1) ≤ r → 1 ≤ r →
      ⌈l i n - θ⌉₊ + (i.1 + 1) ≤ ⌊r - θ⌋₊ + 1 := by
    intro r i n hr h1r
    have h2 := ((hiff i n (⌈l i n - θ⌉₊ + i.1)).2 ⟨by omega, by omega⟩).2
    have h3 : ⌈l i n - θ⌉₊ + (i.1 : ℕ) ≤ ⌊r - θ⌋₊ := by
      rw [Nat.le_floor_iff (by linarith)]; linarith
    omega
  let pt : ℕ → ℕ → ℕ → E3 := fun x y z => WithLp.toLp 2 ![x + θ, y + θ, z + θ]
  have hpt : ∀ i x y z, pt x y z ∈ slab (l i) ((i.1 : ℕ) + 1) ↔
      (⌈l i 0 - θ⌉₊ ≤ x ∧ x < ⌈l i 0 - θ⌉₊ + (i.1 + 1)) ∧
      (⌈l i 1 - θ⌉₊ ≤ y ∧ y < ⌈l i 1 - θ⌉₊ + (i.1 + 1)) ∧
      (⌈l i 2 - θ⌉₊ ≤ z ∧ z < ⌈l i 2 - θ⌉₊ + (i.1 + 1)) := by
    intro i x y z
    rw [← hiff, ← hiff, ← hiff]
    simp only [slab, mem_ofPred_eq, Fin.forall_fin_succ, IsEmpty.forall_iff, and_true]
    rfl
  have hptint : ∀ i x y z, pt x y z ∈ slab (l i) ((i.1 : ℕ) + 1) →
      pt x y z ∈ interior (slab (l i) ((i.1 : ℕ) + 1)) := by
    intro i x y z h
    rw [interior_slab]
    intro n
    obtain ⟨w, hw⟩ : ∃ w : ℕ, (pt x y z) n = w + θ := by
      fin_cases n
      exacts [⟨x, rfl⟩, ⟨y, rfl⟩, ⟨z, rfl⟩]
    have := h n
    rw [hw] at this ⊢
    refine ⟨lt_of_le_of_ne this.1 ?_, lt_of_le_of_ne this.2 ?_⟩
    · have := hgen i n w; push_cast at this; exact this
    · intro h'
      apply hgen i n ((w : ℤ) - (i.1 + 1))
      push_cast
      linarith
  have hptbox : ∀ x < ⌊a - θ⌋₊ + 1, ∀ y < ⌊b - θ⌋₊ + 1, ∀ z < ⌊c - θ⌋₊ + 1,
      pt x y z ∈ box a b c := by
    intro x hx y hy z hz
    have hx' := (Nat.le_floor_iff (by linarith : 0 ≤ a - θ)).1 (Nat.lt_succ_iff.1 hx)
    have hy' := (Nat.le_floor_iff (by linarith : 0 ≤ b - θ)).1 (Nat.lt_succ_iff.1 hy)
    have hz' := (Nat.le_floor_iff (by linarith : 0 ≤ c - θ)).1 (Nat.lt_succ_iff.1 hz)
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · show (0 : ℝ) ≤ x + θ; positivity
    · show (x : ℝ) + θ ≤ a; linarith
    · show (0 : ℝ) ≤ y + θ; positivity
    · show (y : ℝ) + θ ≤ b; linarith
    · show (0 : ℝ) ≤ z + θ; positivity
    · show (z : ℝ) + θ ≤ c; linarith
  refine ⟨⟨ha, hb, hc⟩, ⟨{
    X := fun i => ⌈l i 0 - θ⌉₊
    Y := fun i => ⌈l i 1 - θ⌉₊
    Z := fun i => ⌈l i 2 - θ⌉₊
    hX := fun i => hin i 0 (ha' i) ha
    hY := fun i => hin i 1 (hb' i) hb
    hZ := fun i => hin i 2 (hc' i) hc
    cover := ?_ }⟩⟩
  intro x hx y hy z hz
  have hmem := hptbox x hx y hy z hz
  rw [← hU] at hmem
  obtain ⟨i, hi⟩ := mem_iUnion.1 hmem
  refine ⟨i, (hpt i x y z).1 hi, fun j hj => ?_⟩
  by_contra hne
  exact Set.disjoint_left.1 (hd j i hne) (hptint j x y z ((hpt j x y z).2 hj)) (hptint i x y z hi)

/-- The shift can be chosen in any given interval. -/
theorem Fills.exists_grid {n k : ℕ} (hn : 0 < n) (hk : 0 < k) {a b c : ℝ} (h : Fills n k a b c) {p q : ℝ}
    (hp : 0 ≤ p) (hpq : p < q) (hq : q ≤ 1) :
    ∃ θ, p < θ ∧ θ < q ∧ (1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c) ∧
      Nonempty (GridTiling n (⌊a - θ⌋₊ + 1) (⌊b - θ⌋₊ + 1) (⌊c - θ⌋₊ + 1) k) := by
  obtain ⟨l, hU, hd⟩ := h.exists_slabs
  obtain ⟨θ, hθ, hnm⟩ := (Set.Ioo_infinite hpq).exists_notMem_finite
    (Set.finite_range fun i : (Fin n × Fin k) × Fin 3 => Int.fract (l i.1 i.2))
  have h0 : 0 < θ := lt_of_le_of_lt hp hθ.1
  have h1 : θ < 1 := lt_of_lt_of_le hθ.2 hq
  refine ⟨θ, hθ.1, hθ.2, grid_of_slabs hn hk l hU hd h0 h1 fun i m z hz => hnm ⟨(i, m), ?_⟩⟩
  simp only
  rw [hz, Int.fract_intCast_add, Int.fract_eq_self]
  exact ⟨h0.le, h1⟩

/-- An axis-parallel cube is a cube. -/
theorem isCube_slab (l : Fin 3 → ℝ) (s : ℝ) : IsCube s (slab l s) := by
  refine ⟨IsometryEquiv.addLeft (WithLp.toLp 2 l), ?_⟩
  ext x
  constructor
  · intro hx
    refine ⟨x - WithLp.toLp 2 l, ?_, by simp⟩
    have h : ∀ n, 0 ≤ (x - WithLp.toLp 2 l) n ∧ (x - WithLp.toLp 2 l) n ≤ s := by
      intro n
      have := hx n
      simp only [PiLp.sub_apply]
      constructor <;> linarith [this.1, this.2]
    exact ⟨h 0, h 1, h 2⟩
  · rintro ⟨y, hy, rfl⟩ n
    have h : 0 ≤ y n ∧ y n ≤ s := by
      fin_cases n
      exacts [hy.1, hy.2.1, hy.2.2]
    simp only [IsometryEquiv.addLeft_apply, PiLp.add_apply]
    constructor <;> linarith [h.1, h.2]

/-- Conversely, a tiling of an integer grid gives a filling of the box. -/
theorem GridTiling.fills {n A B C k : ℕ} (T : GridTiling n A B C k) (hA : 0 < A) (hB : 0 < B)
    (hC : 0 < C) : Fills n k A B C := by
  let l : Fin n × Fin k → Fin 3 → ℝ := fun i => ![T.X i, T.Y i, T.Z i]
  refine ⟨fun j i => slab (l (j, i)) ((j : ℕ) + 1), fun j i => isCube_slab _ _, ?_, ?_⟩
  · apply Subset.antisymm
    · refine iUnion_subset fun j => iUnion_subset fun i => fun x hx => ?_
      have h1 : ((T.X (j, i) : ℕ) : ℝ) + ((j : ℕ) + 1) ≤ A := by exact_mod_cast T.hX (j, i)
      have h2 : ((T.Y (j, i) : ℕ) : ℝ) + ((j : ℕ) + 1) ≤ B := by exact_mod_cast T.hY (j, i)
      have h3 : ((T.Z (j, i) : ℕ) : ℝ) + ((j : ℕ) + 1) ≤ C := by exact_mod_cast T.hZ (j, i)
      have x0 : ((T.X (j, i) : ℕ) : ℝ) ≤ x 0 ∧ x 0 ≤ T.X (j, i) + ((j : ℕ) + 1) := hx 0
      have x1 : ((T.Y (j, i) : ℕ) : ℝ) ≤ x 1 ∧ x 1 ≤ T.Y (j, i) + ((j : ℕ) + 1) := hx 1
      have x2 : ((T.Z (j, i) : ℕ) : ℝ) ≤ x 2 ∧ x 2 ≤ T.Z (j, i) + ((j : ℕ) + 1) := hx 2
      have p0 : (0 : ℝ) ≤ T.X (j, i) := by positivity
      have p1 : (0 : ℝ) ≤ T.Y (j, i) := by positivity
      have p2 : (0 : ℝ) ≤ T.Z (j, i) := by positivity
      exact ⟨⟨by linarith [x0.1], by linarith [x0.2]⟩, ⟨by linarith [x1.1], by linarith [x1.2]⟩,
        ⟨by linarith [x2.1], by linarith [x2.2]⟩⟩
    · intro x hx
      have cell : ∀ {r : ℝ} {N : ℕ}, 0 < N → 0 ≤ r → r ≤ N →
          ∃ n < N, (n : ℝ) ≤ r ∧ r ≤ n + 1 := by
        intro r N hN h0 hr
        rcases lt_or_ge ⌊r⌋₊ N with h | h
        · exact ⟨_, h, Nat.floor_le h0, (Nat.lt_floor_add_one r).le⟩
        · have h' : (N : ℝ) ≤ r := (Nat.le_floor_iff h0).1 h
          have hN' : ((N - 1 : ℕ) : ℝ) = N - 1 := by rw [Nat.cast_sub hN]; simp
          exact ⟨N - 1, by omega, by rw [hN']; linarith, by rw [hN']; linarith⟩
      obtain ⟨n0, hn0, a0, b0⟩ := cell hA hx.1.1 hx.1.2
      obtain ⟨n1, hn1, a1, b1⟩ := cell hB hx.2.1.1 hx.2.1.2
      obtain ⟨n2, hn2, a2, b2⟩ := cell hC hx.2.2.1 hx.2.2.2
      obtain ⟨⟨j, i⟩, ⟨h0, h1, h2⟩, -⟩ := T.cover n0 hn0 n1 hn1 n2 hn2
      refine mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨i, ?_⟩⟩
      have conv : ∀ {P n : ℕ} {r : ℝ}, (n : ℝ) ≤ r → r ≤ n + 1 → P ≤ n ∧ n < P + ((j : ℕ) + 1) →
          (P : ℝ) ≤ r ∧ r ≤ P + ((j : ℕ) + 1) := by
        intro P n r ha hb h
        have e1 : (P : ℝ) ≤ n := by exact_mod_cast h.1
        have e2 : (n : ℝ) + 1 ≤ P + ((j : ℕ) + 1) := by exact_mod_cast h.2
        constructor <;> linarith
      intro n
      fin_cases n
      exacts [conv a0 b0 h0, conv a1 b1 h1, conv a2 b2 h2]
  · intro j i j' i' hne
    rw [Set.disjoint_left]
    intro x hx hx'
    rw [interior_slab] at hx hx'
    have conv : ∀ {P : ℕ} {r : ℝ} {j : Fin n}, (P : ℝ) < r → r < P + ((j : ℕ) + 1) →
        P ≤ ⌊r⌋₊ ∧ ⌊r⌋₊ < P + ((j : ℕ) + 1) := by
      intro P r j h1 h2
      have h0 : 0 ≤ r := le_trans (by positivity) h1.le
      refine ⟨Nat.le_floor h1.le, (Nat.floor_lt h0).2 ?_⟩
      push_cast; exact h2
    have c0 := conv (j := j) (hx 0).1 (hx 0).2
    have c1 := conv (j := j) (hx 1).1 (hx 1).2
    have c2 := conv (j := j) (hx 2).1 (hx 2).2
    have d0 := conv (j := j') (hx' 0).1 (hx' 0).2
    have d1 := conv (j := j') (hx' 1).1 (hx' 1).2
    have d2 := conv (j := j') (hx' 2).1 (hx' 2).2
    have e0 := T.hX (j, i); have e1 := T.hY (j, i); have e2 := T.hZ (j, i)
    obtain ⟨m, -, hu⟩ := T.cover ⌊x 0⌋₊ (lt_of_lt_of_le c0.2 e0) ⌊x 1⌋₊ (lt_of_lt_of_le c1.2 e1)
      ⌊x 2⌋₊ (lt_of_lt_of_le c2.2 e2)
    exact hne ((hu (j, i) ⟨c0, c1, c2⟩).trans (hu (j', i') ⟨d0, d1, d2⟩).symm)

end CubeBox
