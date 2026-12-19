import ProductFibres.ScaleCosts

/-! The two-scale estimate with the original quantifier order. -/
noncomputable section
namespace ProductFibres.Splice
open MeasureTheory Metric Set Filter Topology Blocks
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [MeasurableSpace Z] [BorelSpace Z]

/-- At scale t the exact product law is a finite mixture of fresh tails
under translations followed by t times a frame. -/
def stopped (μ : Measure E) (G : Set (Frame E)) (L t : ℝ) : Prop :=
  ∃ (m : ℕ) (p : Fin m → ℝ≥0∞) (b : Fin m → E) (C : Fin m → Frame E),
    (∀ i, C i ∈ bounded G L) ∧
      μ = ∑ i, p i • μ.map (fun x => b i + t • (C i).val x)

def joint (μ : Measure E) (S : Set (E →L[ℝ] Y)) (T : Set (E →L[ℝ] Z))
    (u v : ℝ) : Prop :=
  ∃ H A a : ℝ, 0 < H ∧ 0 < A ∧ 0 < a ∧ ∀ᶠ t in 𝓝[>] (0:ℝ),
    ∀ P ∈ S, ∀ Q ∈ T, ∃ ξ : Measure E, ξ ≤ μ ∧ 1-ENNReal.ofReal (H*t^a) ≤ ξ univ ∧
      ∀ y z, ξ ((P ⁻¹' closedBall y (t^2)) ∩ (Q ⁻¹' closedBall z t)) ≤
        ENNReal.ofReal (A*t^(u+v))

theorem uniform_two {μ : Measure E} [IsProbabilityMeasure μ]
    {K : Set E} (hk : Bornology.IsBounded K) (hK : ∀ᵐ x ∂μ, x ∈ K)
    {G : Set (Frame E)} {L : ℝ} (hL : 0 < L)
    (hw : ∀ᶠ t in 𝓝[>] (0:ℝ), stopped μ G L t)
    {S : Set (E →L[ℝ] Y)} {T : Set (E →L[ℝ] Z)}
    (hT : IsCompact T) {u v : ℝ} (hc : uniform μ T v)
    (hf : uniform μ (observations S (bounded G L)) u) : joint μ S T u v := by
  obtain ⟨D,hD⟩ := Metric.isBounded_iff.mp hk
  obtain ⟨N,hN,hT'⟩ := norm_bound hT
  let d := N*L*max D 0
  have hd : 0 ≤ d := by unfold d; positivity
  obtain ⟨A,a,hA,ha,hcoarse⟩ := enlarge hc (show 0 < d+1 by positivity)
  obtain ⟨B,b,hB,hb,hfine⟩ := hf
  refine ⟨A+B,A*B,min a b,by positivity,by positivity,lt_min ha hb,?_⟩
  filter_upwards [hcoarse,hfine,hw,self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))]
    with t hc' hf' hw' ht ht'
  change 0 < t at ht
  change t < 1 at ht'
  intro P hP Q hQ
  obtain ⟨m,p,z,C,hC,hμ⟩ := hw'
  let f (i : Fin m) (x : E) := z i + t • (C i).val x
  have hm (i : Fin m) : Measurable (f i) :=
    (continuous_const.add (continuous_const.smul (C i).val.continuous)).measurable
  have hdist (i : Fin m) : ∀ x ∈ K, ∀ y ∈ K, dist (Q (f i x)) (Q (f i y)) ≤ d*t :=
    diameter (fun _ hx _ hy => (hD hx hy).trans (le_max_left D 0)) hN.le hL.le Q
      (hT' Q hQ) (C i) (hC i).1.1 (z i) ht
  have hlinear (i : Fin m) : ∀ᵐ x ∂μ, P (f i x) =
      P (z i) + t • (P.comp (C i).val) x :=
    Filter.Eventually.of_forall fun x => by simp only [f,map_add,map_smul,ContinuousLinearMap.comp_apply]
  have h₀ := hc' Q hQ
  rw [add_mul,one_mul] at h₀
  have h₁ (i : Fin m) := hf' (P.comp (C i).val) ⟨(P,C i),⟨hP,hC i⟩,rfl⟩
  obtain ⟨ξ,hξ,hmass,hcap⟩ :=
    two_scale hK p f hm hμ Q.continuous.measurable hdist P.continuous.measurable ht
      (fun i => P.comp (C i).val) (fun i => P (z i)) hlinear h₀ h₁
  refine ⟨ξ,hξ,(retention_power ht ht'.le hA hB).trans hmass,?_⟩
  intro y z'
  rw [sq,inter_comm,← product_power ht hA]
  exact hcap z' y

end ProductFibres.Splice
