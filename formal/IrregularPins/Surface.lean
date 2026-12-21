import IrregularPins.Band

/-! The exact surface, a positive two-sided gain, and persistence after decreasing the exponents. -/

noncomputable section
open Finset SpreadProjections PinnedProfiles PairedEntropy Real
open scoped Classical

namespace IrregularPins


structure Surface (d s t q : ℝ) : Prop where
  dim : 3 ≤ d
  pos : 0 < q
  source : q ≤ s
  pin : q ≤ t
  top : q < d-1
  eq : s+((d-1)*t+q)/(d+1) = d

def surplus (d q ζ β : ℝ) := gain q (weight (d-1)) ζ β (zoomFraction d ζ)
def opening (d q : ℝ) := min ((1-weight (d-1))*q/32) ((d-1-q)/8)

variable {d s t q ζ β : ℝ}

theorem Surface.nonneg (P : Surface d s t q) : 0 ≤ d-1 := P.pos.le.trans P.top.le

theorem Surface.weighted (P : Surface d s t q) :
    s + weight (d-1)*t + (1-weight (d-1))*q/2 = d := by
  have hp : 0 < d+1 := by linarith [P.dim]
  have he := P.eq
  rw [← eq_sub_iff_add_eq',div_eq_iff hp.ne'] at he
  unfold weight
  rw [show d-1+2=d+1 by ring]
  field_simp
  linarith only [he]

theorem Surface.sum (P : Surface d s t q) : d < s+t := by
  have hh := mul_pos (sub_pos.mpr (weight_lt P.nonneg))
    (show 0 < t-q/2 by linarith [P.pos,P.pin])
  linarith only [P.weighted,hh]

theorem Surface.opening (P : Surface d s t q) :
    0 < IrregularPins.opening d q ∧
    IrregularPins.opening d q < (1-weight (d-1))*q/16 ∧
    IrregularPins.opening d q < (d-1-q)/4 := by
  have hw := mul_pos (sub_pos.mpr (weight_lt P.nonneg)) P.pos
  have ht := sub_pos.mpr P.top
  unfold IrregularPins.opening
  exact ⟨lt_min (by positivity) (by positivity),
    (min_le_left _ _).trans_lt (by linarith only [hw]),
    (min_le_right _ _).trans_lt (by linarith only [ht])⟩

theorem Surface.gain_pos (P : Surface d s t q) (hb : 0 < β)
    (hz : 0 < ζ) (hz₀ : ζ < (1-weight (d-1))*q/16) :
    0 < surplus d q ζ β := by
  have hw := sub_pos.mpr (weight_lt P.nonneg)
  unfold surplus gain lowGain highGain zoomFraction
  have hd : 0 < d := by linarith [P.dim]
  exact lt_min (by linarith only [hz,hz₀]) (by positivity)

theorem Surface.cost (P : Surface d s t q) {r : ℝ} (hr : 0 ≤ r) :
    shortfall (d-1) (s-2*r) (t-2*r) q (weight (d-1)) ≤ 4*r := by
  unfold shortfall
  linarith only [P.weighted,mul_le_mul_of_nonneg_right (weight_lt P.nonneg).le hr]

/-- Pick r before later patch and frequency constants. The floor hypothesis
is precisely the nonintegrality of q in the positive range. -/
theorem Surface.pick (P : Surface d s t q) (hb : 0 < β)
    (hz : 0 < ζ) (hz₀ : ζ < (1-weight (d-1))*q/16)
    (hf : (⌊q⌋₊:ℝ) < q) :
    ∃ η r : ℝ, 0 < η ∧ 25*η < surplus d q ζ β ∧ 0 < r ∧ 8*r < η ∧
      d < (s-2*r)+(t-2*r) ∧ (⌊q⌋₊:ℝ) < q-3*r ∧
      8*r < β*zoomFraction d ζ ∧ 0 < s-2*r ∧ 0 < t-2*r := by
  let η := surplus d q ζ β / 64
  have hg := P.gain_pos hb hz hz₀
  have hη : 0 < η := by unfold η; positivity
  have hd : 0 < d := by linarith [P.dim]
  have hm : 0 < β*zoomFraction d ζ := by unfold zoomFraction; positivity
  have he := lt_min (lt_min hη (sub_pos.mpr P.sum)) (lt_min (sub_pos.mpr hf) hm)
  obtain ⟨a,ha,h⟩ := exists_between he
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := lt_min_iff.mp h |>.imp_left lt_min_iff.mp
  obtain ⟨h₄,h₅⟩ := lt_min_iff.mp h₃
  refine ⟨η,a/8,hη,by unfold η; linarith only [hg],by positivity,by linarith only [h₁],
    by linarith only [h₂,ha],by linarith only [h₄,ha],by linarith only [h₅],?_,?_⟩
  · linarith only [h₄,ha,P.source,Nat.cast_nonneg (α:=ℝ) ⌊q⌋₊]
  · linarith only [h₄,ha,P.pin,Nat.cast_nonneg (α:=ℝ) ⌊q⌋₊]

end IrregularPins
