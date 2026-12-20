import WeightedSpectrum.FourBudget
import WeightedSpectrum.AffineBoxes

/-! The observer need not know a cut point. Its two counters choose a
common cover, and the corresponding card estimate holds against every
word in the group separately. -/

noncomputable section
namespace WeightedSpectrum.Four
open Finset
open scoped Classical
open Affine (boxes card_boxes floor_mem_boxes card_union_real)

namespace System
variable (S : System)

def Fits (w : Word) (i : ℕ × ℕ) : Prop :=
  ∃ v z : Word, ∃ e u : ℕ, w = v ++ z ∧ S.Record v i.1 i.2 ∧ S.Walk z e u

theorem group_exists (w : Word) : ∃ i, S.Fits w i := by
  obtain ⟨v,z,a,b,e,u,h⟩ := S.split w
  exact ⟨(a,b),v,z,e,u,h⟩

def group (w : Word) := (S.group_exists w).choose

theorem fits (w : Word) : S.Fits w (S.group w) := (S.group_exists w).choose_spec

theorem group_bound (w : Word) :
    (S.group w).1 ≤ w.length*S.k ∧ (S.group w).2 ≤ w.length := by
  obtain ⟨v,z,e,u,rfl,h,_⟩ := S.fits w
  obtain ⟨hu,hd⟩ := h.bound
  rw [List.length_append, Nat.add_mul]
  omega

end System

namespace Costs
variable {S : System} (C : Costs S)

def cells (R : ℝ) (i : ℕ × ℕ) : Finset ℕ :=
  (C.compressed i.1 i.2).biUnion (fun z =>
    boxes (R*S.act z 0) (R*((1/2)^i.1*(1/(S.a : ℝ))^i.2)))

theorem cells_mem {w : Word} {x R : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hR : 0 ≤ R) :
    ⌊R * S.act w x⌋₊ ∈ C.cells R (S.group w) := by
  obtain ⟨v,z,e,u,rfl,h,_⟩ := S.fits w
  obtain ⟨b,hb,hc,he⟩ := h.compress C.aux (x:=1/C.U) (y:=1/C.V) rfl (fun _ => rfl)
  have hy := (S.act_range v (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 from ⟨le_rfl,zero_le_one⟩)).1
  refine mem_biUnion.mpr ⟨b,mem_filter.mpr ⟨level_iff.mpr hb,hc⟩,?_⟩
  rw [S.act_append, S.act_affine v (S.act z x), ← he, ← h.ratio, mul_add, ← mul_assoc]
  have ht := S.act_range z hx
  exact floor_mem_boxes (mul_nonneg hR hy) (mul_nonneg hR (weight_pos S.factor_pos v).le)
    ⟨ht.1,ht.2.trans (by norm_num)⟩

theorem cells_card {w : Word} {R : ℝ}
    (hR : 0 ≤ R) (hr : R * weight S.factor w ≤ 1) :
    ((C.cells R (S.group w)).card : ℝ) ≤ 4 * weight C.budget w := by
  obtain ⟨v,z,e,u,rfl,h,q⟩ := S.fits w
  have hpos := weight_pos S.factor_pos z
  have hge : 1 ≤ weight C.budget z := by
    have hle : weight S.factor z ≤ 1 := (S.word_contraction z).trans
      (pow_le_one₀ (by linarith [S.rate_bounds.1]) S.rate_bounds.2.le)
    exact (C.terminal q).trans (mul_le_of_le_one_left (weight_pos C.budget_pos z).le hle)
  have hb : R * weight S.factor v ≤ weight C.budget z := by
    rw [weight_append, ← mul_assoc] at hr
    apply le_of_mul_le_mul_right _ hpos
    exact hr.trans ((C.terminal q).trans_eq (mul_comm _ _))
  have he := h.weight_formula (f:=C.budget) (x:=C.U) (y:=C.V)
    C.v_pos.ne' rfl rfl (fun _ => rfl)
  calc
    _ ≤ (C.compressed (S.group (v ++ z)).1 (S.group (v ++ z)).2).card *
        (4 * weight C.budget z) := by
      apply card_union_real
      intro b _
      rw [← h.ratio]
      exact card_boxes _ (mul_nonneg hR (weight_pos S.factor_pos v).le) hb hge
    _ ≤ weight C.budget v * (4 * weight C.budget z) :=
      mul_le_mul_of_nonneg_right ((C.compressed_card _ _).trans_eq he.symm) (by linarith)
    _ = _ := by rw [weight_append]; ring

end Costs
end WeightedSpectrum.Four
