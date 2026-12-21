import ReflectedPins.Trace

/-! Pointwise comparisons between two real probes, with an explicit cost before taking limits. -/

noncomputable section
open Finset Real
open scoped Classical

namespace ReflectedPins


namespace Rows

variable {n i j : ℕ} {p q C E r δ : ℝ} (R : Rows n p q E)

theorem increase (h : R.M i < R.M j) : ∃ b ∈ R.S, i ≤ b ∧ b < j := by
  by_contra! hw
  apply h.not_ge
  apply Nat.cast_le.mpr
  apply card_le_card
  intro b hb
  obtain ⟨hb,hb'⟩ := mem_filter.mp hb
  exact mem_filter.mpr ⟨hb,lt_of_not_ge fun hi => hb'.not_ge (hw b hb hi)⟩

theorem mass_mono (h : i ≤ j) : R.M i ≤ R.M j := by
  apply Nat.cast_le.mpr
  apply card_le_card
  intro b hb
  exact mem_filter.mpr ⟨(mem_filter.mp hb).1,(mem_filter.mp hb).2.trans_le h⟩

theorem source_mono (h : i ≤ j) : R.X i ≤ R.X j :=
  sum_le_sum_of_subset_of_nonneg (range_mono h) (fun _ _ _ => R.spatial _)

theorem bracket (g : Gain p q C r) (hg : R.Gap C r)
    (h : R.M i < R.M j) :
    C*R.M i+R.X (2*i) ≤ p*(j:ℝ)+thresholdCost n p q E C r := by
  obtain ⟨b,hb,hi,hj⟩ := R.increase h
  have hv := R.finite_charge g hg hb
  unfold z at hv
  have hz := mul_le_mul_of_nonneg_left (R.mass_mono hi) g.charge
  have hx := R.source_mono (Nat.mul_le_mul_left 2 hi)
  have hp := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hj.le : (b:ℝ) ≤ j)
    (R.qpos.trans R.qle)
  have hc := (R.block_nn g).trans (R.base_cost g)
  unfold thresholdCost
  linarith only [hv,hz,hx,hp,hc,g.charge,R.pos,mul_nonneg g.charge R.pos.le]

theorem probes {x y a b : ℝ} (g : Gain p q C r) (hg : R.Gap C r)
    (hd : 0 < δ) (hd' : δ ≤ 1) (he : E ≤ δ^2*n)
    (hi : a*n ≤ R.M (index n x)+δ*n)
    (hx : b*n ≤ R.X (index n (2*x))+δ*n)
    (hm : R.M (index n x) < R.M (index n y)) :
    C*a+b ≤ p*y+(testFactor p q C r+C+1)*δ := by
  obtain ⟨u,hu,hux,huy⟩ := R.increase hm
  have hu' : (u:ℝ) < (n:ℝ)*y := Nat.lt_ceil.mp huy
  have hu'' : index n (2*x) ≤ 2*u := by
    apply Nat.ceil_le.mpr
    rw [Nat.cast_mul,Nat.cast_two]
    linarith only [Nat.ceil_le.mp hux]
  have hm' := (mul_le_mul_of_nonneg_left hi g.charge).trans
    (mul_le_mul_of_nonneg_left (add_le_add (R.mass_mono hux) le_rfl) g.charge)
  have hx' := hx.trans (add_le_add (R.source_mono hu'') le_rfl)
  have hp := mul_le_mul_of_nonneg_left hu'.le (R.qpos.trans R.qle)
  have hc := (R.block_nn g).trans (R.base_cost g)
  have hc' : chargeCost n p q E C r ≤ thresholdCost n p q E C r := by
    unfold thresholdCost
    linarith only [hc,g.charge,R.pos,mul_nonneg g.charge R.pos.le]
  have hn : 0 < (n:ℝ) := pos_of_mul_pos_right (R.pos.trans_le he) (sq_nonneg _)
  have hv := R.finite_charge g hg hu
  unfold z at hv
  apply le_of_mul_le_mul_right _ hn
  linarith only [hm',hx',hp,hv,hc'.trans (R.threshold_decay g hd hd' he)]

end Rows

end ReflectedPins
