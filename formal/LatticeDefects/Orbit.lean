import ReturnEntropy.Certificate

/-!
An actual two-sided circle orbit, its centered finite squares and the
energy charged to marks. The open right boundary costs one column.
-/

noncomputable section

namespace LatticeDefects

open Finset Real

abbrev Site := ℤ × ℤ
abbrev ArrayLaw := Site → UnitAddCircle

structure Orbit (p q : ℕ) (z : ArrayLaw) : Prop where
  east : ∀ i j : ℤ, z (i+1,j) = p • z (i,j)
  north : ∀ i j : ℤ, z (i,j+1) = q • z (i,j)

def box (c : Site) (r : ℕ) : Finset Site :=
  Icc (c.1-r) (c.1+r) ×ˢ Icc (c.2-r) (c.2+r)

theorem mem_box {a c : Site} {r : ℕ} :
    a ∈ box c r ↔ (c.1-r ≤ a.1 ∧ a.1 ≤ c.1+r) ∧
      (c.2-r ≤ a.2 ∧ a.2 ≤ c.2+r) := by
  simp only [box, mem_product, mem_Icc]

theorem box_mono (c : Site) {r R : ℕ} (h : r ≤ R) : box c r ⊆ box c R := by
  intro a ha
  rw [mem_box] at ha ⊢
  omega

theorem card_box (c : Site) (r : ℕ) : (box c r).card = (2*r+1)^2 := by
  simp only [box, card_product, Int.card_Icc, sq]
  congr 1 <;> omega

def marks (z : ArrayLaw) (u : ℝ) (c : Site) (r : ℕ) :=
  (box c r).filter (fun a => u ≤ ‖z a‖)

theorem marks_mono (z : ArrayLaw) (u : ℝ) (c : Site) {r R : ℕ}
    (h : r ≤ R) : marks z u c r ⊆ marks z u c R :=
  filter_subset_filter _ (box_mono c h)

variable {p q : ℕ} {z : ArrayLaw} {u : ℝ}

theorem Orbit.forward (hz : Orbit p q z) (x y : ℤ) (i j : ℕ) :
    z (x+i,y+j) = (p^i * q^j) • z (x,y) := by
  induction i with
  | zero =>
    simp only [Nat.cast_zero, add_zero, pow_zero, one_mul]
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.cast_succ, ← add_assoc, hz.north, ih, pow_succ', mul_smul]
  | succ i ih =>
    rw [Nat.cast_succ, ← add_assoc, hz.east, ih, pow_succ', mul_assoc, ← mul_smul]

/-- Match the centered sum to the exact observable and normalization
used in ReturnEntropy.squareLaw. -/
theorem Orbit.orbitMean (hz : Orbit p q z) (c : Site) (r : ℕ)
    (f : UnitAddCircle → ℝ) :
    ReturnEntropy.orbitMean p q (2*r+1) f (z (c.1-r,c.2-r)) =
      (∑ a ∈ box c r, f (z a)) / ((2*r+1 : ℕ) : ℝ)^2 := by
  unfold ReturnEntropy.orbitMean
  congr 1
  refine sum_bij (fun a _ => (c.1-r+a.1.val,c.2-r+a.2.val)) ?_ ?_ ?_ ?_
  · intro a _
    rw [mem_box]
    dsimp
    omega
  · intro a _ b _ h
    simp only [Prod.mk.injEq, add_right_inj, Nat.cast_inj] at h
    exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
  · intro a ha
    rw [mem_box] at ha
    refine ⟨(⟨(a.1-(c.1-r)).toNat, by omega⟩,
      ⟨(a.2-(c.2-r)).toNat, by omega⟩), mem_univ _, ?_⟩
    apply Prod.ext <;> dsimp <;> omega
  · intro a _
    rw [hz.forward]
    rfl

theorem half_bound (x : UnitAddCircle) : ‖x‖ ≤ 1 / 2 := by
  simpa using (AddCircle.norm_le_half_period 1 (x := x) (one_ne_zero : (1 : ℝ) ≠ 0))

/-- Below half the period, multiplication has no wrap in the
shortest representative. -/
theorem norm_scale (x : UnitAddCircle) (h : (p : ℝ) * ‖x‖ ≤ 1 / 2) :
    ‖p • x‖ = (p : ℝ) * ‖x‖ := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  have hz : (((round t : ℤ) : ℝ) : UnitAddCircle) = 0 := by
    have ha : ((round t : ℤ) : ℝ) = (round t) • (1 : ℝ) := by
      rw [zsmul_eq_mul, mul_one]
    rw [ha, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero]
  have ht : ((t - round t : ℝ) : UnitAddCircle) = (t : UnitAddCircle) := by
    rw [AddCircle.coe_sub, hz, sub_zero]
  change (p : ℝ) * ‖(t : UnitAddCircle)‖ ≤ 1/2 at h
  change ‖p • (t : UnitAddCircle)‖ = (p : ℝ) * ‖(t : UnitAddCircle)‖
  rw [UnitAddCircle.norm_eq] at h
  rw [UnitAddCircle.norm_eq, ← ht, ← AddCircle.coe_nsmul, nsmul_eq_mul]
  have bound : |(p : ℝ) * (t - round t)| ≤ |(1 : ℝ)| / 2 := by
    simpa [abs_mul] using h
  rw [(AddCircle.norm_coe_eq_abs_iff 1 (one_ne_zero : (1 : ℝ) ≠ 0)).mpr bound,
    abs_mul, Nat.abs_cast]

def east (a : Site) : Site := (a.1+1,a.2)

theorem point_budget (hz : Orbit p q z) (hp : 2 ≤ p)
    (small : (p : ℝ) * u ≤ 1 / 2) (a : Site) :
    2 * ‖z a‖^2 ≤ ‖z (east a)‖^2 + if u ≤ ‖z a‖ then (1 : ℝ) else 0 := by
  split
  · nlinarith [half_bound (z a), norm_nonneg (z a), sq_nonneg ‖z (east a)‖]
  · rename_i h
    have hsmall := (mul_le_mul_of_nonneg_left (le_of_not_ge h)
        (Nat.cast_nonneg p : (0 : ℝ) ≤ p)).trans small
    have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
    have hscale := mul_le_mul_of_nonneg_right hp' (norm_nonneg (z a))
    rw [east, hz.east, norm_scale _ hsmall]
    nlinarith [norm_nonneg (z a), sq_nonneg ‖z a‖]

/-- Summing the shifted observable loses only the rightmost column.
The exact factor 2 is convenient for the telescoping inequality. -/
theorem energy_le_marks (hz : Orbit p q z) (hp : 2 ≤ p)
    (small : (p : ℝ) * u ≤ 1 / 2) (c : Site) (r : ℕ) :
    ∑ a ∈ box c r, ‖z a‖^2 ≤ ((marks z u c r).card : ℝ) + ((2*r+1 : ℕ) : ℝ) := by
  let E (a : Site) := ‖z a‖^2
  let edge := ({c.1 + r + 1} : Finset ℤ) ×ˢ Icc (c.2-r) (c.2+r)
  have bound : ∑ a ∈ edge, E a ≤ ((2*r+1 : ℕ) : ℝ) := by
    have hc : edge.card = 2*r+1 := by
      simp only [edge, card_product, card_singleton, one_mul, Int.card_Icc]
      omega
    calc
      _ ≤ ∑ _a ∈ edge, (1 : ℝ) := by
        refine sum_le_sum fun a _ => ?_
        unfold E
        nlinarith [half_bound (z a), norm_nonneg (z a)]
      _ = _ := by rw [sum_const, nsmul_eq_mul, hc, mul_one]
  have sub : (box c r).image east ⊆ box c r ∪ edge := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    rw [mem_box] at hb
    simp only [mem_union, mem_box, east, edge, mem_product, mem_singleton, mem_Icc]
    omega
  have inj : Set.InjOn east (box c r : Set Site) := by
    intro a _ b _ h
    simp only [east, Prod.mk.injEq, add_left_inj] at h
    exact Prod.ext h.1 h.2
  have shifted : (∑ a ∈ box c r, E (east a)) ≤
      ∑ a ∈ box c r, E a + ((2*r+1 : ℕ) : ℝ) := by
    rw [← sum_image inj]
    refine (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sq_nonneg _)).trans ?_
    have hpos : 0 ≤ ∑ a ∈ box c r ∩ edge, E a :=
      sum_nonneg fun _ _ => sq_nonneg _
    linarith [sum_union_inter (s₁ := box c r) (s₂ := edge) (f := E)]
  have total := sum_le_sum (s := box c r) (fun a _ => point_budget hz hp small a)
  rw [← mul_sum, sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul, mul_one] at total
  unfold marks
  unfold E at shifted
  linarith

end LatticeDefects
