import ConditionalPowers.ActualCopySmallBall
import ConditionalPowers.VectorCopyTail

/-! The small-ball and tail inequalities hold on the same actual
atomic probability of the normalized tuple of prefix increments. -/
noncomputable section
namespace ConditionalPowers.ActualCopyCaps
open MeasureTheory Set Metric Finset DyadicEnergy GaussianMajorant NormalizedCopies
  ActualCopySmallBall VectorCopyTail
open scoped RealInnerProductSpace ENNReal
variable {V I J K : Type*} [Fintype I] [Fintype J] [Fintype K] [Nonempty K] [DecidableEq J]
  [MeasurableSpace I] [MeasurableSingletonClass I]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

omit [MeasurableSpace I] [MeasurableSingletonClass I] [FiniteDimensional ℝ V]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [BorelSpace V] in
theorem atomic_finset_apply (p : I→ℝ) (hp : ∀ i,0≤p i) (Z : I→V)
    (S : Set V) [DecidablePred (fun i=>Z i∈S)] (hS : MeasurableSet S) :
    atomic (fun i=>ENNReal.ofReal (p i)) Z S=ENNReal.ofReal (∑ i with Z i∈S,p i) := by
  rw [atomic,Measure.finset_sum_apply,ENNReal.ofReal_sum_of_nonneg (fun i _=>hp i),Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  rw [Measure.smul_apply,Measure.dirac_apply' _ hS,smul_eq_mul]
  by_cases hi : Z i∈S
  · simp [hi]
  · simp [hi]

omit [MeasurableSpace I] [MeasurableSingletonClass I] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [Fintype I] [DecidableEq J] in
theorem phase_cutoff_from_copy_count (Z : J→I→V) {D R : ℝ} (hD : 0≤D)
    (hJ : 0<(Fintype.card J:ℝ)) (hN : 4*R*D≤Real.sqrt (Fintype.card J:ℝ))
    (hZ : ∀ j i,‖Z j i‖≤D) (ξ : V) (hξ : ‖ξ‖≤R) (j : J) (i a : I) :
    |(-2*Real.pi/(Real.sqrt (Fintype.card J:ℝ)))*(⟪ξ,Z j i⟫-⟪ξ,Z j a⟫)|≤Real.pi := by
  let N := Real.sqrt (Fintype.card J:ℝ)
  have hN₀ : 0<N := Real.sqrt_pos.mpr hJ
  have h := (norm_sub_le (Z j i) (Z j a)).trans (add_le_add (hZ j i) (hZ j a))
  have hD' := (abs_real_inner_le_norm ξ (Z j i-Z j a)).trans
    ((mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hξ (add_nonneg hD hD)))
  rw [inner_sub_right] at hD'
  change |(-2*Real.pi/N)*(⟪ξ,Z j i⟫-⟪ξ,Z j a⟫)|≤Real.pi
  rw [abs_mul,abs_div,abs_of_pos hN₀,abs_of_nonpos (by linarith [Real.pi_pos] : -2*Real.pi≤0)]
  have hn : 0≤-(-2*Real.pi)/N := div_nonneg (by linarith [Real.pi_pos]) hN₀.le
  refine (mul_le_mul_of_nonneg_left hD' hn).trans ?_
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hN₀).mpr
  nlinarith only [mul_le_mul_of_nonneg_left hN Real.pi_pos.le]

omit [FiniteDimensional ℝ V] in
theorem actual_normalized_copy_tail
    (p : J→I→ℝ) (Z : J→I→V) (hp : ∀ j i,0≤p j i) (hp1 : ∀ j,∑ i,p j i=1)
    (b : OrthonormalBasis K ℝ V) (hJ : 0<(Fintype.card J:ℝ))
    (D : ℝ) (hD : 0<D) (hZ : ∀ j i,‖Z j i‖≤D)
    (hCenter : ∀ ξ : V, ∀ j,∑ i,p j i*⟪ξ,Z j i⟫=0) :
    let μ := atomic (fun w : J→I => ENNReal.ofReal (∏ j,p j (w j))) (normalizedPosition Z)
    let d := (Module.finrank ℝ V:ℝ)
    μ univ≤1 ∧ ∀ y : V, μ {x | ‖y‖/2<‖x‖}≤
       ENNReal.ofReal (2*d)*ENNReal.ofReal (Real.exp (-(1/(2*D^2*d))*‖y‖^2/4)) := by
  classical
  dsimp only
  let q (w : J→I) := ∏ j,p j (w j)
  let W := normalizedPosition Z
  let μ := atomic (fun w=>ENNReal.ofReal (q w)) W
  have hq (w : J→I) : 0≤q w := Finset.prod_nonneg fun j _=>hp j (w j)
  have hq1 : ∑ w,q w=1 := by
    unfold q
    rw [← Fintype.prod_sum]
    simp only [hp1,Finset.prod_const_one]
  have hμ : μ univ≤1 := by
    dsimp only [μ,atomic]
    simp only [Measure.finset_sum_apply,Measure.smul_apply,Measure.dirac_apply_of_mem (mem_univ _),
      smul_eq_mul,mul_one,← ENNReal.ofReal_sum_of_nonneg (fun i _=>hq i),hq1,ENNReal.ofReal_one,le_refl]
  refine ⟨hμ,?_⟩
  intro y
  change μ {x | ‖y‖/2<‖x‖}≤_
  unfold μ
  rw [atomic_finset_apply q hq W _ (measurableSet_lt measurable_const continuous_norm.measurable),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have h := copy_euclidean_tail p Z hp hp1 b hJ (fun k j=>hCenter (b k) j) hD hZ
    (t:=‖y‖/2) (by positivity)
  have he : Fintype.card K=Module.finrank ℝ V := (Module.finrank_eq_card_basis b.toBasis).symm
  have hd : 0<(Module.finrank ℝ V:ℝ) := by
    rw [← he]
    exact_mod_cast (Fintype.card_pos : 0<Fintype.card K)
  rw [he] at h
  simp only [mem_setOf_eq,W,q]
  refine le_trans ?_ (h.trans_eq ?_)
  · exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun _ hi=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2.le⟩)
      (fun i _ _=>hq i)
  · congr 1
    congr 1
    field_simp
    ring

theorem actual_normalized_copy_caps
    (p : J→I→ℝ) (Z : J→I→V) (hp : ∀ j i,0≤p j i) (hp1 : ∀ j,∑ i,p j i=1)
    (b : OrthonormalBasis K ℝ V) (G : Finset J)
    (hJ : 0<(Fintype.card J:ℝ)) (hG : (Fintype.card J:ℝ)/2≤G.card)
    (R κ D : ℝ) (hR : 0≤R) (hκ : 0<κ) (hD : 0<D) (hZ : ∀ j i,‖Z j i‖≤D)
    (hCenter : ∀ ξ : V, ∀ j,∑ i,p j i*⟪ξ,Z j i⟫=0)
    (hDiff : ∀ ξ : V, ‖ξ‖≤R → ∀ j i a,
      |(-2*Real.pi/(Real.sqrt (Fintype.card J:ℝ)))*(⟪ξ,Z j i⟫-⟪ξ,Z j a⟫)|≤Real.pi)
    (hVar : ∀ ξ : V, ‖ξ‖≤R → ∀ j∈G, κ*‖ξ‖^2 ≤ ∑ i,p j i*(⟪ξ,Z j i⟫)^2)
    {s : ℝ} (hs : 0<s) (hFreq : Real.exp (-(s^2/2)*R^2)≤s^Module.finrank ℝ V) :
    let μ := atomic (fun w : J→I => ENNReal.ofReal (∏ j,p j (w j))) (normalizedPosition Z)
    let d := (Module.finrank ℝ V:ℝ)
    let A := Real.exp (Real.pi^2)*((1/(4*κ))^(d/2)+2^(d/2))
    μ univ≤1 ∧ (∀ y,μ (closedBall y s)≤ENNReal.ofReal (A*s^Module.finrank ℝ V)) ∧
      ∀ y : V, μ {x | ‖y‖/2<‖x‖}≤
            ENNReal.ofReal (2*d)*ENNReal.ofReal (Real.exp (-(1/(2*D^2*d))*‖y‖^2/4)) := by
  classical
  dsimp only
  let q (w : J→I) := ∏ j,p j (w j)
  let W := normalizedPosition Z
  let μ := atomic (fun w=>ENNReal.ofReal (q w)) W
  have hq (w : J→I) : 0≤q w := Finset.prod_nonneg fun j _=>hp j (w j)
  have hq1 : ∑ w,q w=1 := by
    unfold q
    rw [← Fintype.prod_sum]
    simp only [hp1,Finset.prod_const_one]
  have hμ : μ univ≤1 := by
    dsimp only [μ,atomic]
    simp only [Measure.finset_sum_apply,Measure.smul_apply,Measure.dirac_apply_of_mem (mem_univ _),
      smul_eq_mul,mul_one,← ENNReal.ofReal_sum_of_nonneg (fun i _=>hq i),hq1,ENNReal.ofReal_one,le_refl]
  refine ⟨hμ,?_,?_⟩
  · intro y
    change μ (closedBall y s)≤_
    unfold μ
    rw [atomic_finset_apply q hq W _ isClosed_closedBall.measurableSet]
    apply ENNReal.ofReal_le_ofReal
    have H := normalized_copies_ball p Z hp hp1 G hJ hG R κ hR hκ
      (fun ξ _ => hCenter ξ) hDiff hVar s hs y
    simp only [mem_closedBall,W,q]
    refine H.trans ?_
    have H' := mul_le_mul_of_nonneg_right hFreq
      (by positivity : 0≤(2:ℝ)^((Module.finrank ℝ V:ℝ)/2))
    nlinarith only [mul_le_mul_of_nonneg_left H' (Real.exp_nonneg (Real.pi^2))]
  · exact (actual_normalized_copy_tail p Z hp hp1 b hJ D hD hZ hCenter).2

end ConditionalPowers.ActualCopyCaps
