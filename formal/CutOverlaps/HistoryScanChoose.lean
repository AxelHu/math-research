import CutOverlaps.HistoryScanRecipe

/-! Calibration of the two neighbouring powers. The initial
offset c in the crossing is chosen before the integer M. Only
then choose the minimum active scales J. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components
variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}
    {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    {X Y Z : Type}

namespace Frame
open Disks
local notation "W" => RealMultipliers.word φ
variable {z x y d a τ : ℂ} {E α B t ε δ R S e : ℝ} {M : ℕ}

variable [Fintype A] (g : Ground F K D I V i r)
    {P Q B₀ O U V₀ : List A} {p : ℕ}

variable {c H u j : ℕ}
variable {L J : ℕ} {η : ℝ}

theorem noise_mono (pB : 0 ≤ B) {s s' t t' : ℝ} (h : s ≤ s') (k : t ≤ t') :
    noise g B s t ≤ noise g B s' t' := by
  have m := zero_le_one.trans g.data.large
  have l := g.data.loss_nn
  have o := zero_le_one.trans g.one
  unfold noise
  gcongr

theorem noise_small (B : ℝ) (pos : 0 < e) :
    ∀ᶠ n : ℕ in atTop, noise g B (‖r‖^n) (period n) ≤ e := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg r) g.base.small
  have u : Tendsto (fun n : ℕ => noise g B (‖r‖^n) (period n)) atTop (𝓝 0) := by
    have a := h.mul_const g.C
    simpa only [noise,mul_zero,zero_mul,add_zero] using
      ((a.const_mul B).add ((a.const_mul g.data.loss).mul_const B)).add
        (((Ball.periods_zero.const_mul g.data.loss).mul_const g.data.maximum).mul_const B)
  exact (u.eventually_lt_const pos).mono fun _ h => h.le

theorem recipe (pa : 0 < α) (pb : 0 < B) (pos : 0 < η) (H : ℕ) :
    ∃ c J M : ℕ, ∃ ε e S : ℝ, Recipe g α B η H c J M ε e S := by
  let ε := min 1 (η/128)
  have pe : 0 < ε := by unfold ε; positivity
  have ps : 8*ε < η/8 := by
    have h : ε ≤ η/128 := min_le_right _ _
    linarith only [h,pos]
  have near : Tendsto (fun n : ℕ => g.data.maximum*B * period n) atTop (𝓝 0) := by
    simpa only [mul_zero] using Ball.periods_zero.const_mul (g.data.maximum*B)
  obtain ⟨c,small⟩ := (near.eventually_lt_const (mul_pos pe g.base.pos)).exists
  let S := (g.data.maximum*(2:ℝ)^(c+H))/α
  have px := zero_lt_one.trans_le g.data.large
  have large : 0 ≤ S := by unfold S; positivity
  obtain ⟨M,data⟩ := budget g S
  have pn := Walk.expense_nn M
  let e := η/8*α / ((Walk.expense M + 1)*8*g.data.maximum^2)
  have price : Walk.expense M * (8*e) * g.data.maximum^2 ≤ η/8*α := by
    have eq : e*((Walk.expense M+1)*8*g.data.maximum^2) = η/8*α :=
      div_mul_cancel₀ _ (by positivity)
    have non : 0 ≤ e * g.data.maximum^2 := by unfold e; positivity
    linarith only [eq,non]
  have fine : 0 < e := by unfold e; positivity
  obtain ⟨d,pd,margin⟩ := g.base.core.compact.exists_cthickening_subset_open
    isOpen_interior g.base.sub
  have pay : Tendsto (fun j : ℕ => Walk.expense M*period j + 8*ε) atTop (𝓝 (8*ε)) := by
    simpa only [mul_zero,zero_add] using
      (Ball.periods_zero.const_mul (Walk.expense M)).add_const (8*ε)
  obtain ⟨J,cl,noise',inside,cheap⟩ := ((eventually_ge_atTop c).and
    ((noise_small g B fine).and ((Ball.periods_zero.eventually_lt_const pd).and
      (pay.eventually_lt_const ps)))).exists
  refine ⟨c,J,M,ε,e,S,cl,pa,pos,⟨pe.le,min_le_left _ _⟩,fine,large,data,small.le,
    (div_mul_cancel₀ _ pa.ne').symm.le,price,?_,?_,?_⟩
  · intro j hj x hx
    exact (closedBall_subset_closedBall ((Jet.anti hj).trans inside.le)).trans
      ((closedBall_subset_cthickening hx d).trans (margin.trans interior_subset))
  · intro j hj p hp
    exact (noise_mono g pb.le
      (pow_le_pow_of_le_one (norm_nonneg r) g.base.small.le hp) (Jet.anti hj)).trans noise'
  intro j hj
  exact (add_le_add (mul_le_mul_of_nonneg_left (Jet.anti hj) pn) le_rfl).trans cheap.le

end Frame

end CutOverlaps.History.Sets.Scan
