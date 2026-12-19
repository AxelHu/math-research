import ConditionalPowers.GridResidualTime
import Mathlib.Tactic
noncomputable section
open Real Set Metric
namespace ConditionalPowers.SourceExponentChoice

/-- Select the block length only after the two finite window costs and
the entropy constant are known. A strict dimension margin absorbs them;
no relation between the final deletion rate and the ball exponent is
required. -/
theorem choose_time (s t A Z B l₀ : ℝ) (hs : 0≤s) (h : s<t) :
    ∃ l : ℝ,0<l ∧ l₀≤l ∧ ∃ u : ℝ,B<u ∧
      s≤(u-B)/l ∧ u+1+Z≤t*l-A := by
  let v := (B+2+Z+A)/(t-s)
  let l := max 1 (max l₀ v)
  have hl : 0<l := zero_lt_one.trans_le (le_max_left _ _)
  have hl₀ : l₀≤l := (le_max_left _ _).trans (le_max_right _ _)
  have hv : v≤l := (le_max_right _ _).trans (le_max_right _ _)
  have hh : B+2+Z+A≤l*(t-s) := (div_le_iff₀ (sub_pos.mpr h)).mp hv
  refine ⟨l,hl,hl₀,s*l+B+1,by nlinarith [mul_nonneg hs hl.le],?_,?_⟩
  · apply (le_div_iff₀ hl).mpr
    linarith
  · nlinarith

/-- The comparison projections may be chosen inside the original
compact family; the number of net points is fixed before M and the
discard is shared by every subsequently chosen target. -/
theorem net {E : Type*} [NormedAddCommGroup E] (D : Set E) (hD : IsCompact D)
    (r : ℝ) (hr : 0<r) : ∃ S : Finset E,(∀ q∈S,q∈D) ∧ ∀ P∈D,∃ q∈S,‖q-P‖≤r := by
  classical
  obtain ⟨S,hSD,hF,hCov⟩ := hD.finite_cover_balls hr
  refine ⟨hF.toFinset,fun q hq=>hSD (hF.mem_toFinset.mp hq),?_⟩
  intro P hp
  obtain ⟨q,hq,hP⟩ := mem_iUnion₂.mp (hCov hp)
  refine ⟨q,hF.mem_toFinset.mpr hq,?_⟩
  rw [norm_sub_rev,←dist_eq_norm]
  exact hP.le
#print axioms choose_time
#print axioms net
end ConditionalPowers.SourceExponentChoice
