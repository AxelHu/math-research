import MultiplicativeConvolutions.GlobalAnalyticSublevel
import MultiplicativeConvolutions.LocalCylinderLoss
import MultiplicativeConvolutions.UniformCodedSublevel
import Mathlib.Topology.MetricSpace.Thickening

/-! The actual product-law sublevel estimate on a compact subset of a
connected open domain, uniform over a compact parameter family with
continuous analytic jets and no identically zero members. -/
noncomputable section
set_option maxHeartbeats 1500000
namespace MultiplicativeConvolutions.CompactUniformAnalyticSublevel
open Set Metric Finset MeasureTheory MeasureTheory.Measure
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.UniformAnalyticJet
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.ActualStoppedProductIdentity
open MultiplicativeConvolutions.LocalCylinderLoss
open MultiplicativeConvolutions.UniformCodedSublevel
open MultiplicativeConvolutions.CodedPolynomialExclusions
open MultiplicativeConvolutions.BernoulliPrefixLaw
open MultiplicativeConvolutions.GlobalAnalyticSublevel
open scoped ENNReal

variable {I Z : Type*} [Fintype I] [DecidableEq I] {m : ℕ} [NeZero m]
variable [TopologicalSpace Z] [CompactSpace Z]

theorem compact_uniform_analytic_sublevel
    (E : I→Set ℝ) (S : ∀ i,CodingData (E i) m)
    (μ : I→Measure (Fin m)) [∀ i,IsProbabilityMeasure (μ i)]
    (hμ : ∀ i,(centeredLaw (S i) (μ i)).support.Infinite)
    (b s : I→Fin m→ℝ) (h : ∀ i j z,((S i).S j).map z=b i j+s i j*z)
    (hs : ∀ i j,0 < |s i j|) {a B : ℝ} (ha : 0<a) (hA : ∀ i j,a≤clockDuration (s i) j)
    (hB0 : 0<B) (hB : ∀ i j,clockDuration (s i) j≤B)
    {Ω K : Set (I→ℝ)} (hΩ : IsOpen Ω) (hpΩ : IsPreconnected Ω)
    (hK : IsCompact K) (hKΩ : K⊆Ω)
    (f : Z→(I→ℝ)→ℝ) (hf : ∀ z,AnalyticOnNhd ℝ (f z) Ω)
    (hJ : ∀ n,ContinuousOn (fun z : Z×(I→ℝ)=>iteratedFDeriv ℝ n (f z.1) z.2)
      (Set.univ ×ˢ Ω))
    (hnf : ∀ z,∃ x∈Ω,f z x≠0) :
    ∃ α C : ℝ,0<α ∧ 0<C ∧ ∀ z u,0<u → u<1 →
      (Measure.pi (fun i=>rawLaw (S i) (μ i))).real {x∈K | |f z x|≤u}≤C*u^α := by
  classical
  obtain ⟨d,hd,hΩd⟩ := hK.exists_cthickening_subset_open hΩ hKΩ
  let η := d/2
  have hη : 0<η := half_pos hd
  let K₁ := cthickening η K
  let K₂ := cthickening d K
  have hK₁ : IsCompact K₁ := hK.cthickening
  have hK₂ : IsCompact K₂ := hK.cthickening
  have hK₁Ω : K₁⊆Ω := (cthickening_mono (show η≤d by dsimp [η]; linarith) K).trans hΩd
  letI : CompactSpace K₁ := isCompact_iff_compactSpace.mp hK₁
  let param (p : Z×K₁) : Z×(I→ℝ) := (p.1,p.2.1)
  have hCont (n : ℕ) : Continuous (fun p : Z×K₁=>iteratedFDeriv ℝ n (f p.1) p.2.1) :=
    (hJ n).comp_continuous
      (show Continuous param from continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
      (fun p=>⟨Set.mem_univ _,hK₁Ω p.2.2⟩)
  obtain ⟨M₀,δ,hδ,HJ⟩ := compact_uniform_nonzero_order
    (fun n (p : Z×K₁)=>‖iteratedFDeriv ℝ n (f p.1) p.2.1‖)
    (fun n=>(hCont n).norm)
    (fun p=>some_nonzero_jet hpΩ (hf p.1) (hK₁Ω p.2.2) (hnf p.1))
  let M := M₀+1
  have hM : 0<M := Nat.succ_pos _
  have hJet (p : Z×K₁) : ∃ n≤M,iteratedFDeriv ℝ n (f p.1) p.2.1≠0 := by
    obtain ⟨n,hn,H⟩ := HJ p
    exact ⟨n,hn.trans (Nat.le_succ _),norm_pos_iff.mp (hδ.trans_le H)⟩
  have hD0 (i : I) : 0≤(S i).D := by
    simpa only [dist_self] using ((S i).diameter_bound _ (S i).center_mem _ (S i).center_mem)
  let R := ∑ i,(S i).D
  have hR : 0≤R := Finset.sum_nonneg (fun i _=>hD0 i)
  have hCarry (y : I→ℕ→Fin m) : ‖jointCode E S y‖≤R := by
    apply (pi_norm_le_iff_of_nonneg hR).mpr
    intro i
    have H := (S i).diameter_bound _ ((S i).code_mem (y i)) _ (S i).center_mem
    exact (by simpa only [jointCode,centeredCode,Real.norm_eq_abs,←Real.dist_eq] using H : ‖jointCode E S y i‖≤(S i).D).trans
      (Finset.single_le_sum (fun i _=>hD0 i) (Finset.mem_univ i))
  obtain ⟨L₀,hL₀⟩ := (isCompact_univ.prod hK₂).bddAbove_image
    ((hJ (M+1)).mono (Set.prod_mono Subset.rfl hΩd)).norm
  let L := max L₀ 0
  have hL : 0≤L := le_max_right _ _
  have hNext (p : Z×K₁) (w : I→ℝ) (hw : ‖w‖≤η) (t : ℝ) (ht : t∈Set.Icc (0:ℝ) 1) :
      p.2.1+t • w∈Ω ∧ ‖iteratedFDeriv ℝ (M+1) (f p.1) (p.2.1+t • w)‖≤L := by
    have hDist : dist (p.2.1+t • w) p.2.1≤η := by
      rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hw
    have hP₁ := mem_cthickening_of_dist_le _ _ η K₁ p.2.2 hDist
    have hP₂ : p.2.1+t • w∈K₂ := by
      apply (show cthickening η K₁⊆K₂ from by
        dsimp [K₁,K₂]
        have H := cthickening_cthickening_subset hη.le hη.le K
        rwa [show η+η=d by dsimp [η]; ring] at H) hP₁
    exact ⟨hΩd hP₂,(hL₀ ⟨(p.1,p.2.1+t • w),⟨Set.mem_univ _,hP₂⟩,rfl⟩).trans (le_max_left _ _)⟩
  obtain ⟨n,ε,k,hε,hk,p,hp,HU⟩ := uniform_local_analytic_cylinder_loss E S μ hμ
    (fun z : Z×K₁=>f z.1) (fun z : Z×K₁=>z.2.1) M hΩ (fun z=>hf z.1)
    (fun z=>hK₁Ω z.2.2) (fun n _=>hCont n) hJet hη (Real.exp_pos _)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hB0.le)) zero_le_one hR hL hCarry hNext
  let F (z : Z) (v : I→ℝ) := if v∈K then f z v else 1
  let ε' := min ε (min 1 (η/(R+1)))
  let k' := min k (1/2)
  let p' := min p 1
  have hε' : 0<ε' := lt_min hε (lt_min one_pos (by positivity))
  have hk' : 0<k' := lt_min hk (by norm_num)
  have hp' : 0<p' := lt_min hp (by norm_num)
  obtain ⟨α,C,c,hα,hC,hc,H⟩ := uniform_coded_power_bound_from_uniform_witness E S μ b s h hs
    ha hA hB0 hB hM F n hε' hk' hp' (by
      intro ζ q hq hqε z _ v hv
      have hq1 : q≤1 := hqε.le.trans ((min_le_right _ _).trans (min_le_left _ _))
      have hSmall : k'*q^M<1 :=
        (mul_le_of_le_one_right hk'.le (pow_le_one₀ hq.le hq1)).trans_lt
          ((min_le_right _ _).trans_lt (by norm_num))
      have hFar (y : I→ℕ→Fin m) (hz : z∉K₁) : (z+fun i=>q*v i*jointCode E S y i)∉K := by
        let w (i : I) := q*v i*jointCode E S y i
        have hW : ‖w‖≤q*R := by
          apply (pi_norm_le_iff_of_nonneg (mul_nonneg hq.le hR)).mpr
          intro i
          have Hi : |jointCode E S y i|≤R := (norm_le_pi_norm _ i).trans (hCarry y)
          calc
            ‖w i‖=q*(|v i| * |jointCode E S y i|) := by simp [w,Real.norm_eq_abs,abs_of_pos hq,mul_assoc]
            _ ≤ q*(1*R) := mul_le_mul_of_nonneg_left (mul_le_mul (hv i).2 Hi (abs_nonneg _) zero_le_one) hq.le
            _ = q*R := by rw [one_mul]
        have Hq : q*(R+1)≤η := (le_div_iff₀ (by positivity)).mp
          (hqε.le.trans ((min_le_right _ _).trans (min_le_right _ _)))
        intro hIn
        apply hz
        apply mem_cthickening_of_dist_le _ (z+w) η K hIn
        rw [dist_comm,dist_eq_norm,add_sub_cancel_left]
        exact hW.trans (by linarith only [Hq,hq])
      by_cases hz : z∈K₁
      · obtain ⟨G,hG,hDist⟩ := HU q hq (hqε.trans_le (min_le_left _ _)) (ζ,⟨z,hz⟩) v hv
        refine ⟨G,(min_le_left _ _).trans hG,fun w hw y hy=>?_⟩
        by_cases hyK : (z+fun i=>q*v i*jointCode E S y i)∈K
        · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans_lt
            (by simpa only [F,if_pos hyK] using hDist w hw y hy)
        · simpa only [F,if_neg hyK,abs_one] using hSmall
      · refine ⟨Finset.univ,?_ ,fun _ _ y _=>?_⟩
        · have E' : (⋃ j∈(Finset.univ : Finset (I→Fin n→Fin m)),jointCell j)=Set.univ := by
            apply Set.eq_univ_of_forall
            intro y
            obtain ⟨w,hw⟩ := jointCell_cover n y
            exact mem_iUnion.mpr ⟨w,mem_iUnion.mpr ⟨Finset.mem_univ _,hw⟩⟩
          rw [E',measure_univ]
          exact min_le_right _ _
        · simpa only [F,if_neg (hFar y hz),abs_one] using hSmall)
  let c' := min c 1
  have hc' : 0<c' := lt_min hc one_pos
  let C' := max C (1/(c'^α))
  refine ⟨α,C',hα,hC.trans_le (le_max_left _ _),?_⟩
  intro z u hu hu1
  let P := Measure.pi (fun i=>rawLaw (S i) (μ i))
  by_cases huc : u<c'
  · have hSet : {x | |F z x|≤u} = {x∈K | |f z x|≤u} := by
      ext x
      by_cases hKx : x∈K <;> simp [F,hKx,not_le.mpr hu1]
    have hmSet : MeasurableSet {x | |F z x|≤u} := by
      rw [hSet]
      exact (hK.isClosed.isClosed_le ((hf z).continuousOn.mono hKΩ).abs continuousOn_const).measurableSet
    have hMeas : Measurable (rawCode E S) :=
      measurable_pi_lambda _ (fun i=>(S i).code_measurable.comp (measurable_pi_apply i))
    have h'' := H z u hu (huc.trans_le (min_le_left _ _))
    calc
      _ = (Measure.pi (fun i=>law (μ i))).real {x | |F z (rawCode E S x)|≤u} := by
        rw [←hSet,←rawCode_map E S μ,measureReal_def,measureReal_def,Measure.map_apply hMeas hmSet]
        rfl
      _ ≤ C*u^α := h''
      _ ≤ C'*u^α := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · have hpos : 0<c'^α := Real.rpow_pos_of_pos hc' _
    have hLower : c'^α≤u^α := Real.rpow_le_rpow hc'.le (le_of_not_gt huc) hα.le
    calc
      _ ≤ P.real Set.univ := measureReal_mono (Set.subset_univ _)
      _ = 1 := probReal_univ
      _ = (1/(c'^α))*(c'^α) := by field_simp
      _ ≤ C'*u^α := (mul_le_mul_of_nonneg_left hLower (by positivity)).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

end MultiplicativeConvolutions.CompactUniformAnalyticSublevel
