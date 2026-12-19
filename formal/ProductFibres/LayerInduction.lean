import ProductFibres.JointWindow

/-! Fixed-depth estimates. Constants are uniform before selecting the
scale and observations. Once these are fixed, a single measure works for
every assignment of the slots. -/
noncomputable section
namespace ProductFibres.Layers
open MeasureTheory Filter Topology Metric Set Blocks
open scoped ENNReal

variable {I : Type*} [Fintype I] [Nonempty I] {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {Y : I → Type*} [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)]
  [∀ i, MeasurableSpace (Y i)] [∀ i, BorelSpace (Y i)]
  {μ : Measure E} [IsProbabilityMeasure μ]

/-- Exact uniform bounds for every integer allocation. This step uses
one-scale deletion at the requested exponents only. -/
theorem discrete_layers
    {K : Set E} (hk : Bornology.IsBounded K) (hK : ∀ᵐ x ∂μ, x ∈ K)
    {G : Set (Frame E)} {L : ℝ} (hL : 0 < L)
    (hw : ∀ᶠ t in 𝓝[>] (0:ℝ), Splice.stopped μ G L t)
    (D : ∀ i, (E →L[ℝ] Y i) → ℝ)
    (hframe : ∀ i C, C ∈ bounded G L → ∀ P : E →L[ℝ] Y i,
      D i (P.comp C.val) = D i P)
    (u : I → ℝ)
    (hdel : ∀ i (A : Set (E →L[ℝ] Y i)), IsCompact A → (∀ P ∈ A, u i < D i P) →
      Splice.uniform μ A (u i))
    (m : ℕ) {S : ∀ i, Set (E →L[ℝ] Y i)}
    (hS : ∀ i, IsCompact (S i)) (hD : ∀ i, ∀ P ∈ S i, u i < D i P) :
    ∃ H B a : ℝ, 0 < H ∧ 0 < B ∧ 0 < a ∧ ∀ᶠ t in 𝓝[>] (0:ℝ),
      ∀ P : ∀ i, E →L[ℝ] Y i, (∀ i, P i ∈ S i) →
      ∃ ξ : Measure E, ξ ≤ μ ∧ 1 - ENNReal.ofReal (H*t^a) ≤ ξ univ ∧
        caps ξ P u m B t := by
  induction m generalizing S with
  | zero =>
    refine ⟨1,1,1,zero_lt_one,zero_lt_one,zero_lt_one,Eventually.of_forall ?_⟩
    intro t P _
    refine ⟨μ,le_rfl,by rw [measure_univ]; exact tsub_le_self,?_⟩
    intro order n hn y r _
    exact zero_cap (μ:=μ) le_rfl le_rfl hn _
  | succ m ih =>
    let T := fun i => observations (S i) (bounded G L)
    have hT : ∀ i, IsCompact (T i) :=
      fun i => compact_observations (hS i) (compact_bounded G L)
    have hDT : ∀ i, ∀ P ∈ T i, u i < D i P := by
      rintro i _ ⟨⟨P,C⟩,⟨hP,hC⟩,rfl⟩
      exact (hD i P hP).trans_eq (hframe i C hC P).symm
    obtain ⟨H,B,b,hH,hB,hb,hfine⟩ := ih hT hDT
    obtain ⟨diam,hdiam⟩ := Metric.isBounded_iff.mp hk
    choose N hN hnorm using fun i => norm_bound (hS i)
    let M := ∑ i, N i
    have hM : 0 < M := Finset.sum_pos (fun i _ => hN i) Finset.univ_nonempty
    let d := M*L*max diam 0
    have hd : 0 ≤ d := by unfold d; positivity
    obtain ⟨A,a,hA,ha,hcoarse⟩ := simultaneous (S:=S) (u:=u)
      (fun i => hdel i (S i) (hS i) (hD i)) (show 0 < d+1 by positivity)
    refine ⟨A+H,max 1 (A*B),min a b,by positivity,by positivity,lt_min ha hb,?_⟩
    filter_upwards [hcoarse,hfine,hw,self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))]
      with t hc hf hs ht ht'
    change 0 < t at ht
    change t < 1 at ht'
    intro P hP
    obtain ⟨l,p,z,C,hC,hμ⟩ := hs
    have hdist (i : I) (j : Fin l) : ∀ x ∈ K, ∀ y ∈ K,
        dist (P i (z j + t • (C j).val x)) (P i (z j + t • (C j).val y)) ≤ d*t := by
      have hnorm' : ‖P i‖ ≤ M := (hnorm i (P i) (hP i)).trans
        (Finset.single_le_sum (fun k _ => (hN k).le) (Finset.mem_univ i))
      exact diameter (fun _ hx _ hy => (hdiam hx hy).trans (le_max_left diam 0))
        hM.le hL.le (P i) hnorm' (C j) (hC j).1.1 (z j) ht
    have h₀ := hc P hP
    rw [add_mul,one_mul] at h₀
    have h₁ (j : Fin l) := hf (reframe P (C j))
      (fun i => ⟨(P i,C j),⟨hP i,hC j⟩,rfl⟩)
    obtain ⟨ξ,hξ,hret,hcap⟩ := extend_caps (u:=u) hK p z C ht ht'.le hμ hdist hA h₀ h₁
    exact ⟨ξ,hξ,(Splice.retention_power ht ht'.le hA hH).trans hret,hcap⟩

end ProductFibres.Layers
