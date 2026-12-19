import ResonantClocks.DirectionalJets
import ResonantClocks.FibreEscape
import ResonantClocks.LocalDecay

/-! A derivative sublevel bound on a neighborhood implies a bound for
the original function near the same point. -/
noncomputable section
namespace ResonantClocks.Sublevel
open MeasureTheory Filter Topology Real
open SimilarityDimension ResonantClocks.CodedEscape
open scoped ENNReal

variable {I : Type*} [Fintype I] [DecidableEq I]
    {A E : I → Type*} [∀ i, Fintype (A i)] [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
    [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)]
    (D : ∀ i, SIFS (A i) (E i))


open Metric
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {f : (∀ i, E i) → P →L[ℝ] ℝ}

theorem slope_step (hf : ∀ i, (D i).Full) {p : P} {x : ∀ i, E i}
    (h : AnalyticAt ℝ f x) (i : I) (v : E i)
    (hd : ∃ U ∈ 𝓝 (p,x), Controls (law D) (dir f (Pi.single i v)) U) :
    ∃ V ∈ 𝓝 (p,x), Controls (law D) f V := by
  obtain ⟨U,hU,b,hb,hd⟩ := hd
  obtain ⟨r,C,hr,hC,hA,hB⟩ := ball_quadratic h
  obtain ⟨a,c,ha,hc,he⟩ := large_slope D hf i v hC
  obtain ⟨e,he',hs⟩ := add_decay hc (mul_pos hb ha)
  let B := closedBall x r
  let g := dir f (Pi.single i v)
  have hg : AnalyticOnNhd ℝ g B := fun y hy => dir_analytic (hA y hy) _
  have hV : U ∩ Prod.snd ⁻¹' B ∈ 𝓝 (p,x) :=
    inter_mem hU (continuousAt_snd.preimage_mem_nhds (closedBall_mem_nhds x hr))
  refine ⟨_,hV,e,he',?_⟩
  have hlim : Tendsto (fun t : ℝ => a*t) atTop atTop := tendsto_id.const_mul_atTop ha
  filter_upwards [he,hs,hlim.eventually hd] with t ht hs' hd'
  intro q hq
  let S := {y ∈ B | ‖f y q‖ ≤ exp (-t) ∧ exp (-(a*t)) ≤ ‖g y q‖}
  have hm : MeasurableSet S := by
    have h1 : IsClosed {y ∈ B | ‖f y q‖ ≤ exp (-t)} :=
      isClosed_closedBall.isClosed_le (hA.continuousOn.clm_apply continuousOn_const).norm
        continuousOn_const
    have h2 : IsClosed {y ∈ B | exp (-(a*t)) ≤ ‖g y q‖} :=
      isClosed_closedBall.isClosed_le continuousOn_const (hg.continuousOn.clm_apply continuousOn_const).norm
    have hu : S = {y ∈ B | ‖f y q‖ ≤ exp (-t)} ∩ {y ∈ B | exp (-(a*t)) ≤ ‖g y q‖} := by
      ext z
      simp only [S,Set.mem_setOf_eq,Set.mem_inter_iff]
      tauto
    rw [hu]
    exact (h1.inter h2).measurableSet
  have hslope : (law D).real S ≤ exp (-(c*t)) := by
    apply ht S hm
    intro y hy
    refine ⟨(fderiv ℝ f y).flip q,hy.2.2,?_⟩
    intro z hz
    exact pair_bound hq hy.2.1 hz.2.1 (hB y hy.1 z hz.1)
  have hl : (law D).real {y | (q,y) ∈ U ∧ ‖g y q‖ ≤ exp (-(a*t))} ≤ exp (-(b*a*t)) := by
    rw [mul_assoc]
    exact hd' q hq
  apply le_trans _ ((add_le_add hslope hl).trans hs')
  apply le_trans _ (measureReal_union_le _ _)
  refine measureReal_mono ?_
  intro y hy
  rcases le_total (exp (-(a*t))) ‖g y q‖ with hv | hv
  · exact Or.inl ⟨hy.1.2,hy.2,hv⟩
  · exact Or.inr ⟨hy.1.1,hv⟩

theorem jet_bound (hf : ∀ i, (D i).Full) {p : P} {x : ∀ i, E i} (h : AnalyticAt ℝ f x)
    {n : ℕ} (m : Fin n → ∀ i, E i) (hne : iteratedFDeriv ℝ n f x m p ≠ 0) :
    ∃ U ∈ 𝓝 (p,x), Controls (law D) f U := by
  induction n generalizing f with
  | zero =>
    rw [iteratedFDeriv_zero_apply] at hne
    exact value_bound h.continuousAt hne
  | succ n ih =>
    obtain ⟨i,v,hv⟩ := drop_order h hne
    exact slope_step D hf h i v (ih (dir_analytic h _) (Fin.init m) hv)

end ResonantClocks.Sublevel
