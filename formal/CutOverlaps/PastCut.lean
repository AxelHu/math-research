import CutOverlaps.PastReading

/-! Select a near-minimizing direction on one finite past cell only.
The common-error hypothesis can have a different null set for each
fixed direction, since the selected direction is deterministic inside
the integral on that cell. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.Past
open Transfer Cells Packet
open Filter StationaryCut
variable {A K : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] [Fintype K] (p : Process A)
    {s : A → RatioMark K} {c : A → Space K} (r : ClockRange s) (norm : Layout.normalized s c)

variable (i R : ℕ) (L : Path A → K → Fin 7) (hL : Measurable L)
    {e : Path A → ℝ} {α δ : ℝ} {k : ℕ}

def screen (w : Sample A K i R) := (record i R L) ⁻¹' (label Prod.fst).atPoint w

include hL in
theorem cut_atom (long : ⌈k/r.lo⌉₊ ≤ R) (it : Integrable e p.law)
    (nn : ∀ᵐ x ∂p.law, 0 ≤ e x)
    (test : commonLower p r norm k α δ L e)
    (w : Sample A K i R) :
    p.law.real (screen i R L w) * defects p s c i R L hL k α δ w ≤
      (∫ x in screen i R L w, e x ∂p.law) +
      p.law.real (screen i R L w) * (truncation K+1) := by
  let V := (label Prod.fst).atPoint w
  let U := screen i R L w
  let Q := law p i R L
  letI : IsProbabilityMeasure Q := Measure.isProbabilityMeasure_map
    (recorded i R L hL).aemeasurable
  let d := Kernel.sample Q V
  let Y z := observation s c i R (d.value z)
  let M := p.law.real U
  have mnn : 0 ≤ M := measureReal_nonneg
  have cost : 0 ≤ ∫ x in U, e x ∂p.law := integral_nonneg_of_ae (ae_restrict_of_ae nn)
  have sn : 0 ≤ truncation K := abs_nonneg _
  change M * shortfall d.mass Y k δ α ≤ (∫ x in U, e x ∂p.law) + M*(truncation K+1)
  rcases mnn.eq_or_lt with z|live
  · rw [←z,zero_mul,zero_mul,add_zero]
    exact cost
  have hl : 0 < Q.real V := live.trans_eq (pull_mass (preserves p i R L hL) V)
  let u := chosen d.mass Y k δ
  let J := actualGrid r norm k u
  let ν := ProbabilityTheory.cond p.law U
  have b : M*(α*k+2*δ*k) ≤ M*(entropy ν Set.univ J (blank _) + bonus k δ u) +
      (∫ x in U, e x ∂p.law) :=
    local_test p.law (complete_sub hL) J (history_known i R L w) it (test u)
  have h : entropy ν Set.univ J (blank _) ≤
      H d.mass k (fun z => view u (Y z)) + truncation K :=
    code_price p r norm i R L hL long u V hl
  have a : H d.mass k (fun z => view u (Y z)) + bonus k δ u ≤
      depthValue d.mass Y k δ + 2*δ*k + 1 := chosen_price d.mass Y k δ
  rw [shortfall,mul_max_of_nonneg _ _ mnn,mul_zero]
  exact max_le (add_nonneg cost (by positivity)) (by
    linarith only [b,mul_le_mul_of_nonneg_left h mnn,mul_le_mul_of_nonneg_left a mnn])

end CutOverlaps.Dictionary.Past
