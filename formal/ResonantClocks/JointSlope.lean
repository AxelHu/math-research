import ResonantClocks.JointDecay
import ResonantClocks.JointJets
import ResonantClocks.FibreEscape

/-! The scale, threshold, and contraction loss are uniform on an
actual neighbourhood in the product. The large slope test varies
one coordinate in the source, holding the parameter fixed. -/
noncomputable section
namespace ResonantClocks.Joint
open MeasureTheory Filter Topology Real Metric Sublevel
open SimilarityDimension ResonantClocks.CodedEscape

variable {I : Type*} [Fintype I] [DecidableEq I]
    {A E : I → Type*} [∀ i, Fintype (A i)] [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
    [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)]
    (D : ∀ i, SIFS (A i) (E i))
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {f : P × (∀ i, E i) → ℝ} {p : P} {x : ∀ i, E i}

theorem step (hf : ∀ i, (D i).Full) (h : AnalyticAt ℝ f (p,x)) (i : I) (v : E i)
    (hd : ∃ U ∈ 𝓝 (p,x), Decays (law D) (dir f (0,Pi.single i v)) U) :
    ∃ V ∈ 𝓝 (p,x), Decays (law D) f V := by
  obtain ⟨U,hU,b,hb,hd⟩ := hd
  obtain ⟨r,C,hr,hC,hA,hB⟩ := ball_quadratic h
  obtain ⟨a,c,ha,hc,he⟩ := large_slope D hf i v hC
  obtain ⟨e,he',hs⟩ := add_decay hc (mul_pos hb ha)
  let B := closedBall (p,x) r
  let g := dir f (0,Pi.single i v)
  have hg : AnalyticOnNhd ℝ g B := fun y hy => dir_analytic (hA y hy) _
  refine ⟨U ∩ B,inter_mem hU (closedBall_mem_nhds _ hr),e,he',?_⟩
  have hlim : Tendsto (fun t : ℝ => a*t) atTop atTop := tendsto_id.const_mul_atTop ha
  filter_upwards [he,hs,hlim.eventually hd] with t ht hs' hd'
  intro q
  let S := {y | (q,y) ∈ B ∧ ‖f (q,y)‖ ≤ exp (-t) ∧ exp (-(a*t)) ≤ ‖g (q,y)‖}
  have hm : MeasurableSet S := by
    have h1 : IsClosed {z ∈ B | ‖f z‖ ≤ exp (-t)} :=
      isClosed_closedBall.isClosed_le hA.continuousOn.norm continuousOn_const
    have h2 : IsClosed {z ∈ B | exp (-(a*t)) ≤ ‖g z‖} :=
      isClosed_closedBall.isClosed_le continuousOn_const hg.continuousOn.norm
    have hu : S = (fun y => (q,y)) ⁻¹'
        ({z ∈ B | ‖f z‖ ≤ exp (-t)} ∩ {z ∈ B | exp (-(a*t)) ≤ ‖g z‖}) := by
      ext z
      simp only [S,Set.mem_setOf_eq,Set.mem_inter_iff,Set.mem_preimage]
      tauto
    rw [hu]
    exact ((h1.inter h2).preimage (continuous_const.prodMk continuous_id)).measurableSet
  have hslope : (law D).real S ≤ exp (-(c*t)) := by
    apply ht S hm
    intro y hy
    let L := fderiv ℝ f (q,y)
    refine ⟨L.comp (ContinuousLinearMap.inr ℝ P _),hy.2.2,?_⟩
    intro z hz
    have htay := hB (q,y) hy.1 (q,z) hz.1
    have eq : (q,z) - (q,y) = (0,z-y) := Prod.ext (sub_self _) rfl
    rw [eq,Prod.norm_mk,norm_zero,max_eq_right (norm_nonneg _)] at htay
    let t₀ := f (q,z) - f (q,y)
    change ‖L (0,z-y)‖ ≤ _
    rw [show L (0,z-y) = t₀ - (t₀ - L (0,z-y)) by abel]
    apply (norm_sub_le _ _).trans
    exact add_le_add ((norm_sub_le _ _).trans (by rw [two_mul]; exact add_le_add hz.2.1 hy.2.1)) htay
  have hl : (law D).real {y | (q,y) ∈ U ∧ ‖g (q,y)‖ ≤ exp (-(a*t))} ≤ exp (-(b*a*t)) := by
    rw [mul_assoc]
    exact hd' q
  apply le_trans _ ((add_le_add hslope hl).trans hs')
  apply le_trans _ (measureReal_union_le _ _)
  refine measureReal_mono ?_
  intro y hy
  rcases le_total (exp (-(a*t))) ‖g (q,y)‖ with hv | hv
  · exact Or.inl ⟨hy.1.2,hy.2,hv⟩
  · exact Or.inr ⟨hy.1.1,hv⟩

theorem jet (hf : ∀ i, (D i).Full) (h : AnalyticAt ℝ f (p,x))
    {n : ℕ} (m : Fin n → ∀ i, E i) (hne : iteratedFDeriv ℝ n (slice f p) x m ≠ 0) :
    ∃ U ∈ 𝓝 (p,x), Decays (law D) f U := by
  induction n generalizing f with
  | zero =>
    rw [iteratedFDeriv_zero_apply] at hne
    exact nonzero h.continuousAt hne
  | succ n ih =>
    obtain ⟨i,v,hv⟩ := drop h hne
    exact step D hf h i v (ih (dir_analytic h _) (Fin.init m) hv)

end ResonantClocks.Joint
