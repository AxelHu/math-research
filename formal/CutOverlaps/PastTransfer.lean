import CutOverlaps.PastCut

/-! A common lower bound on the complete past suffices uniformly
over the finite past length and all sufficiently long words. -/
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

include hL in
theorem cut_mean (long : ⌈k/r.lo⌉₊ ≤ R) (it : Integrable e p.law)
    (nn : ∀ᵐ x ∂p.law, 0 ≤ e x)
    (test : commonLower p r norm k α δ L e) :
    (∫ w, defects p s c i R L hL k α δ w ∂law p i R L) ≤
      (∫ x, e x ∂p.law) + (truncation K+1) := by
  let f := record i R L
  let mp := preserves p i R L hL
  let Q := law p i R L
  letI : IsProbabilityMeasure Q := Measure.isProbabilityMeasure_map
    (recorded i R L hL).aemeasurable
  let D : Cells (Sample A K i R) := label Prod.fst
  let H := D.read mp.measurable
  let g := defects p s c i R L hL k α δ
  let v := truncation K+1
  have eq : (∫ x, e x ∂p.law) + v = (∫ x, e x + v ∂p.law) := by
    rw [integral_add it (integrable_const v),integral_const,probReal_univ,one_smul]
  rw [eq,←Kernel.transfer mp]
  have a := H.integral_sum p.law MeasurableSet.univ (Kernel.integrable mp g)
  have b := H.integral_sum p.law MeasurableSet.univ
    (show Integrable (fun x => e x + v) p.law from it.add (integrable_const v))
  simp only [Set.univ_inter,setIntegral_univ] at a b
  rw [a,b]
  refine Finset.sum_le_sum fun U hU => ?_
  obtain ⟨x,rfl⟩ := H.represented hU
  have same : Set.EqOn (fun y => g (f y)) (fun _ => g (f x)) (H.atPoint x) := by
    intro y hy
    change g (f y) = g (f x)
    exact congrArg (fun S =>
      let d := Kernel.sample Q S
      shortfall d.mass (fun z => observation s c i R (d.value z)) k δ α)
      (D.stable (show f y ∈ D.atPoint (f x) from hy))
  rw [setIntegral_congr_fun (H.meas _) same,setIntegral_const,smul_eq_mul,
    integral_add it.integrableOn (integrable_const v),setIntegral_const,smul_eq_mul]
  exact cut_atom p r norm i R L hL long it nn test (f x)

theorem profile.finite (front : profile p r norm α δ) :
    finiteProfile p s c α δ := by
  intro ε pos
  obtain ⟨k₀,_,small⟩ := Frames.Pace.stretch (truncation K+1) (half_pos pos)
  filter_upwards [front (ε/2) (half_pos pos),eventually_ge_atTop k₀] with k big le
  refine ⟨⌈k/r.lo⌉₊,?_⟩
  intro i R long L hL
  obtain ⟨e,it,nn,avg,test⟩ := big L hL
  apply (cut_mean p r norm i R L hL long it nn test).trans
  have b := small.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr le) (half_pos pos).le)
  linarith only [avg,b]

end CutOverlaps.Dictionary.Past
