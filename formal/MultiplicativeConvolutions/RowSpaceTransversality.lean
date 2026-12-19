import MultiplicativeConvolutions.AnalyticRowMinors
import MultiplicativeConvolutions.FiniteAnalyticFamilySublevel
import MultiplicativeConvolutions.CompactUniformNonzeroTests

/-! A uniform row-space transversality estimate on the actual product
input law. The rank hypothesis is surjectivity on the test direction's
perpendicular at some point of the connected analytic domain. -/
noncomputable section
set_option maxHeartbeats 1400000
namespace MultiplicativeConvolutions.RowSpaceTransversality
open Set Metric Finset Matrix MeasureTheory MeasureTheory.Measure
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.CodedPolynomialExclusions
open MultiplicativeConvolutions.GlobalAnalyticSublevel
open MultiplicativeConvolutions.FiniteAnalyticFamilySublevel
open MultiplicativeConvolutions.CompactUniformNonzeroTests
open MultiplicativeConvolutions.ActualRowMinors
open MultiplicativeConvolutions.AnalyticRowMinors
open scoped Matrix

variable {I : Type*} [Fintype I] [DecidableEq I] {m r : ℕ} [NeZero m]

theorem row_space_sublevel
    (E : I→Set ℝ) (S : ∀ i,CodingData (E i) m)
    (μ : I→Measure (Fin m)) [∀ i,IsProbabilityMeasure (μ i)]
    (hμ : ∀ i,(centeredLaw (S i) (μ i)).support.Infinite)
    (b s : I→Fin m→ℝ) (h : ∀ i j z,((S i).S j).map z=b i j+s i j*z)
    (hs : ∀ i j,0 < |s i j|) {a B : ℝ} (ha : 0<a) (hA : ∀ i j,a≤clockDuration (s i) j)
    (hB0 : 0<B) (hB : ∀ i j,clockDuration (s i) j≤B)
    {Ω K : Set (I→ℝ)} (hΩ : IsOpen Ω) (hpΩ : IsPreconnected Ω)
    (hK : IsCompact K) (hKΩ : K⊆Ω)
    (A : (I→ℝ)→Matrix (Fin r) I ℝ) (hAnalytic : ∀ i j,AnalyticOnNhd ℝ (fun x=>A x i j) Ω)
    (hrank : ∀ v : I→ℝ,‖v‖=1 → ∃ z∈Ω,∀ y : Fin r→ℝ,∃ x, v ⬝ᵥ x=0 ∧ A z *ᵥ x=y) :
    ∃ α C : ℝ,0<α ∧ 0<C ∧ ∀ (v : I→ℝ),‖v‖=1 → ∀ u>0,
      (Measure.pi (fun i=>rawLaw (S i) (μ i))).real
        {x∈K | ∃ w∈Submodule.span ℝ (Set.range (A x).row),‖v-w‖≤u}≤C*u^α := by
  classical
  let J := Fin (r+1)→I
  let V := Metric.sphere (0 : I→ℝ) 1
  have hV : IsCompact V := isCompact_sphere _ _
  let T := J×Ω
  let test (q : T) (v : I→ℝ) := minor (A q.2.1) q.1 v
  have hTest (v : I→ℝ) (hv : v∈V) : ∃ q : T,test q v≠0 := by
    have hv1 : ‖v‖=1 := by simpa only [V,mem_sphere,dist_zero_right] using hv
    have hv0 : v≠0 := by intro hV0; simp [hV0] at hv1
    obtain ⟨z,hz,hR⟩ := hrank v hv1
    obtain ⟨e,he⟩ := nonzero_augmented_minor (A z) hv0 hR
    exact ⟨(e,⟨z,hz⟩),he⟩
  obtain ⟨G,c,hc,hG⟩ := compact_finite_nonzero_tests hV test
    (fun q=>continuous_minor_in_direction (A q.2.1) q.1) hTest
  let W (q : T) := {v∈V | c≤|test q v|}
  have hW (q : T) : IsCompact (W q) :=
    hV.inter_right (isClosed_le continuous_const (continuous_minor_in_direction _ _).abs)
  let g (p : J×Fin (r+1)) (x : I→ℝ) := cofactor (A x) p.1 p.2
  have hg (p : J×Fin (r+1)) : AnalyticOnNhd ℝ (g p) Ω := analytic_cofactor A hAnalytic p.1 p.2
  let co (e : J) (v : I→ℝ) (p : J×Fin (r+1)) := if p.1=e then v (e p.2) else 0
  have hco (e : J) : Continuous (co e) := continuous_pi (fun p=>by
    by_cases h : p.1=e
    · simpa only [co,if_pos h] using continuous_apply (e p.2)
    · simpa only [co,if_neg h] using (continuous_const : Continuous (fun _ : I→ℝ=>(0:ℝ))))
  have hIdent (e : J) (v x : I→ℝ) : linearFamily g (co e v) x=minor (A x) e v := by
    rw [minor_cofactor_expansion,linearFamily,Fintype.sum_prod_type]
    rw [Finset.sum_eq_single e]
    · exact Finset.sum_congr rfl (fun j _=>by simp [co,g,smul_eq_mul])
    · intro e' _ hne
      simp [co,hne]
    · simp
  let P := ⋃ q∈G, co q.1 '' W q
  have hP : IsCompact P := G.isCompact_biUnion (fun q _=>(hW q).image (hco q.1))
  have hNZ (p : J×Fin (r+1)→ℝ) (hp : p∈P) : ∃ x∈Ω,linearFamily g p x≠0 := by
    obtain ⟨q,hq⟩ := mem_iUnion.mp hp
    obtain ⟨_,hq'⟩ := mem_iUnion.mp hq
    obtain ⟨v,hv,rfl⟩ := hq'
    refine ⟨q.2.1,q.2.2,?_⟩
    rw [hIdent]
    exact abs_pos.mp (hc.trans_le hv.2)
  obtain ⟨α,C,hα,hC,H⟩ := finite_analytic_family_sublevel E S μ hμ b s h hs ha hA hB0 hB
    hΩ hpΩ hK hKΩ g hg hP hNZ
  obtain ⟨L,hL,HL⟩ := compact_minor_distance_bound hK hKΩ A hAnalytic
  let C' := max C 1*L^α
  have hC' : 0<C' := mul_pos (zero_lt_one.trans_le (le_max_right _ _)) (Real.rpow_pos_of_pos hL _)
  refine ⟨α,C',hα,hC',?_⟩
  intro v hv u hu
  have hvV : v∈V := by simpa only [V,mem_sphere,dist_zero_right] using hv
  obtain ⟨q,hq,hqv⟩ := hG v hvV
  have hcoP : co q.1 v∈P := mem_iUnion.mpr ⟨q,mem_iUnion.mpr ⟨hq,⟨v,⟨hvV,hqv⟩,rfl⟩⟩⟩
  let ν := Measure.pi (fun i=>rawLaw (S i) (μ i))
  have hSub : {x∈K | ∃ w∈Submodule.span ℝ (Set.range (A x).row),‖v-w‖≤u}⊆
      {x∈K | |linearFamily g (co q.1 v) x|≤L*u} := by
    rintro x ⟨hx,w,hw,hWdist⟩
    refine ⟨hx,?_⟩
    rw [hIdent]
    exact (HL x hx q.1 v w hw).trans (mul_le_mul_of_nonneg_left hWdist hL.le)
  by_cases hu1 : L*u<1
  · refine (measureReal_mono (μ:=ν) hSub).trans ((H _ hcoP _ (mul_pos hL hu) hu1).trans ?_)
    rw [Real.mul_rpow hL.le hu.le]
    change C*(L^α*u^α) ≤ (max C 1*L^α)*u^α
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by positivity)
  · calc
      _ ≤ ν.real Set.univ := measureReal_mono (Set.subset_univ _)
      _ = 1 := probReal_univ
      _ ≤ (L*u)^α := by
        rw [←Real.one_rpow α]
        exact Real.rpow_le_rpow zero_le_one (le_of_not_gt hu1) hα.le
      _ ≤ C'*u^α := by
        rw [Real.mul_rpow hL.le hu.le]
        change L^α*u^α≤(max C 1*L^α)*u^α
        have h' := mul_le_mul_of_nonneg_right (le_max_right C 1) (show 0≤L^α by positivity)
        rw [one_mul] at h'
        exact mul_le_mul_of_nonneg_right h' (by positivity)

end MultiplicativeConvolutions.RowSpaceTransversality
