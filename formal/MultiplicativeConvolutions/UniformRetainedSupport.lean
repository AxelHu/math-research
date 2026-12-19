import MultiplicativeConvolutions.MarkedBlockSourceLaw
import MultiplicativeConvolutions.CoordinateBallEnergy
import MultiplicativeConvolutions.ActualBoundedFinalStates
/-! Uniform support for the entire posterior canonical piece plus the actual spare coin contribution, without any ball assumption on conditional laws. -/
noncomputable section
namespace MultiplicativeConvolutions.UniformRetainedSupport
open Set Filter MeasureTheory
open MultiplicativeConvolutions.MarkedBlockSourceLaw MultiplicativeConvolutions.RevealedLabelSparseNoise
open MultiplicativeConvolutions.InfiniteSparseFourier MultiplicativeConvolutions.FairCoinFourier
open MultiplicativeConvolutions.ClockMatrixObservations MultiplicativeConvolutions.ActualAffineCalendarCoding
open MultiplicativeConvolutions.CompactSubsystemCoding MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.CanonicalBlockModel MultiplicativeConvolutions.BlockedSpareResampling
open MultiplicativeConvolutions.CoordinateBallEnergy MultiplicativeConvolutions.ActualBoundedFinalStates
open MultiplicativeConvolutions.BlockLabelMultiplicity MultiplicativeConvolutions.DependentStoppedCalendarLaw
open scoped BigOperators
variable {I J : Type*} [Fintype I] [Fintype J] {m : I→ℕ} [∀ i,NeZero (m i)] {E : I→Set ℝ}
omit [Fintype I] [Fintype J] [∀ i,NeZero (m i)] in
theorem noise_bound {q : ℝ} (hq : 0≤q) (hq1 : q<1) (Δ : ℝ) (cal : Calendar) (w : ℕ→Fin 2) :
    |labelNoise q Δ (cal,w)|≤|Δ| *(1-q)⁻¹ := by
  let d (n : ℕ):=coin (labelWeight q Δ cal n) (w n)
  have ht:= (summable_geometric_of_lt_one hq hq1).mul_left |Δ|
  have hb (n : ℕ) : ‖d n‖≤|Δ| *q^n := by
    by_cases h : w n=0
    · simp only [d,coin,h,if_true,norm_zero];positivity
    · simpa only [d,coin,h,if_false,Real.norm_eq_abs] using labelWeight_bound hq Δ cal n
  have hs:=Summable.of_nonneg_of_le (fun n=>norm_nonneg (d n)) hb ht
  change ‖∑' n,d n‖≤_
  exact (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum hb ht).trans_eq
    (by rw [tsum_mul_left,tsum_geometric_of_lt_one hq hq1]))
variable (C : ∀ i,CodingData (E i) (m i)) (b s : ∀ i,Fin (m i)→ℝ)
    (u v : ∀ i,Fin (m i)) {h : ℕ} (hh : 1<h)
theorem uniform_support {a : ℝ} (ha : 0<a) (K : Set (J→I→ℝ)) (hK : IsCompact K) :
    ∃ B : ℝ,0≤B ∧ ∀ P∈K,∀ (z : State I), (∀ i,|(z i).2|≤1) →
    ∀ x cal w,‖eucl (obs P (fun i=>canonicalCoding (C i) (u i) (v i) hh) z x)+
      eucl (matrixRead P (fun i=>(z i).2*spare b s u v hh a cal w i))‖≤B := by
  let S:=fun i=>canonicalCoding (C i) (u i) (v i) hh
  let q:=Real.exp (-((h:ℝ)*a))
  have hq : 0≤q:=(Real.exp_pos _).le
  have hq1 : q<1:=Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos (Nat.cast_pos.mpr (zero_lt_one.trans hh)) ha))
  let M (i:I):=(S i).D+|pairGap (b i) (s i) (u i) (v i)| *(1-q)⁻¹
  let Box:=univ.pi (fun i=>Icc (-(M i)) (M i))
  have hc : IsCompact Box:=isCompact_univ_pi (fun _=>isCompact_Icc)
  let T (z : (J→I→ℝ)×(I→ℝ)):=eucl (matrixRead z.1 z.2)
  have hT : Continuous T:=continuous_eucl.comp (continuous_pi (fun j=>continuous_finset_sum _ (fun i _=>
    ((continuous_apply i).comp ((continuous_apply j).comp continuous_fst)).mul ((continuous_apply i).comp continuous_snd))))
  obtain ⟨B,hB⟩:=(hK.prod hc).exists_bound_of_continuousOn hT.continuousOn
  refine ⟨max 0 B,le_max_left _ _,?_⟩
  intro P hP z hz x cal w
  let U:=centeredObserved S z x
  let Z:=fun i=>(z i).2*spare b s u v hh a cal w i
  have hbox : U+Z∈Box := by
    rw [Set.mem_univ_pi]
    intro i
    apply abs_le.mp
    have hc₀:= (S i).diameter_bound _ ((S i).code_mem (fun n=>x (i,n))) _ (S i).center_mem
    rw [Real.dist_eq] at hc₀
    have hs₀:=noise_bound hq hq1 (pairGap (b i) (s i) (u i) (v i)) (unpack s u v hh cal i) (w i)
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · change |(z i).2*(_-_)|≤_;rw [abs_mul];exact (mul_le_of_le_one_left (abs_nonneg _) (hz i)).trans hc₀
    · change |(z i).2*_|≤_;rw [abs_mul];exact (mul_le_of_le_one_left (abs_nonneg _) (hz i)).trans hs₀
  have hhB := (hB (P,U+Z) ⟨hP,hbox⟩).trans (le_max_right 0 B)
  change ‖eucl (matrixRead P U)+eucl (matrixRead P Z)‖≤_
  convert hhB using 2
  apply WithLp.ofLp_injective
  ext j
  change (∑ i,P j i*U i)+(∑ i,P j i*Z i)=∑ i,P j i*(U i+Z i)
  simp only [mul_add,Finset.sum_add_distrib]
end MultiplicativeConvolutions.UniformRetainedSupport
