import MultiplicativeConvolutions.StationarySampledLabels

/-! A good set of stationary paths whose coarse labels take few
values and fine labels have bounded repetition forces a lower bound
on the actual stationary conditional information. -/
noncomputable section
namespace MultiplicativeConvolutions.StationaryPathEntropyBound
open MeasureTheory Filter Set
open MultiplicativeConvolutions.FiniteEntropyChain
open MultiplicativeConvolutions.FiniteEntropyConditioning
open MultiplicativeConvolutions.FiniteGridObservationEntropy
open MultiplicativeConvolutions.ActualObservationChain
open MultiplicativeConvolutions.FinitePathEntropy
open MultiplicativeConvolutions.StationarySampledLabels
open scoped Classical BigOperators ENNReal

variable {X A B Z : Type*} [MeasurableSpace X] [MeasurableSpace A] [MeasurableSpace B]
  [MeasurableSpace Z] [MeasurableSingletonClass A] [MeasurableSingletonClass B]
  [Fintype A] [Fintype B]

omit [MeasurableSpace A] [MeasurableSpace B] [MeasurableSingletonClass A] [MeasurableSingletonClass B] [Fintype A] [Fintype B] in
def profileCoarse {N : ℕ} (w : Fin N→A×B) : Finset A :=
  Finset.univ.image (fun i=>(w i).1)

omit [MeasurableSpace A] [MeasurableSpace B] [MeasurableSingletonClass A] [MeasurableSingletonClass B] [Fintype A] [Fintype B] in
def profileFineCount {N : ℕ} (w : Fin N→A×B) (b : B) : ℕ :=
  (Finset.univ.filter (fun i=>(w i).2=b)).card

omit [MeasurableSpace A] [MeasurableSpace B] [MeasurableSingletonClass A] [MeasurableSingletonClass B] [Fintype A] in
theorem profile_coarse_support {N : ℕ} (w : Fin N→A×B) (a : A) (ha : a∉profileCoarse w) :
    marginal (empiricalJoint w) a=0 := by
  unfold marginal empiricalJoint
  apply Finset.sum_eq_zero
  intro b _
  apply Finset.sum_eq_zero
  intro i _
  exact if_neg fun h=>ha (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,congrArg Prod.fst h⟩)

omit [MeasurableSpace A] [MeasurableSpace B] [MeasurableSingletonClass A] [MeasurableSingletonClass B] [Fintype B] in
theorem profile_fine_mass {N : ℕ} (w : Fin N→A×B) (b : B) :
    column (empiricalJoint w) b=(profileFineCount w b:ℝ)*(N:ℝ)⁻¹ := by
  unfold column empiricalJoint profileFineCount
  rw [Finset.sum_comm]
  have h (i : Fin N) : (∑ a,if w i=(a,b) then (N:ℝ)⁻¹ else 0)=
      if (w i).2=b then (N:ℝ)⁻¹ else 0 := by
    by_cases hi : (w i).2=b
    · rw [if_pos hi, Finset.sum_eq_single (w i).1]
      · simp [←hi]
      · intro a _ h
        exact if_neg fun hA=>h (congrArg Prod.fst hA).symm
      · simp
    · rw [if_neg hi]
      exact Finset.sum_eq_zero fun a _=>if_neg fun hA=>hi (congrArg Prod.snd hA)
  simp only [h,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]

set_option maxHeartbeats 1000000 in
theorem stationary_path_label_entropy_lower
    {N : ℕ} (hN : 0<N) (Q : Measure X) [IsProbabilityMeasure Q]
    (v : X→Fin N→A×B) (hv : Measurable v) (P : Measure Z) [IsProbabilityMeasure P]
    (f : Z→A) (g : Z→B) (hf : Measurable f) (hg : Measurable g)
    (h : ∀ i : Fin N, Q.map (fun x=>v x i)=P.map (fun x=>(f x,g x)))
    (U : Set X) (K J : ℕ) (hK : 0<K) (hJ : 0<J) (L : ℝ) (hL : 0≤L)
    (hLM : L≤Real.log N-Real.log J-Real.log K)
    (hLists : ∀ x∈U,(profileCoarse (v x)).card≤K ∧ ∀ b,profileFineCount (v x) b≤J) :
    Q.real U*L≤conditionalEntropy (joint P f g) := by
  let G : Finset (Fin N→A×B) := Finset.univ.filter
    (fun w=>(profileCoarse w).card≤K ∧ ∀ b,profileFineCount w b≤J)
  have hG (w : Fin N→A×B) : w∈G ↔ (profileCoarse w).card≤K ∧ ∀ b,profileFineCount w b≤J := by
    simp [G]
  have hCap (w : Fin N→A×B) (hw : w∈G) (b : B) :
      column (empiricalJoint w) b≤(J:ℝ)/(N:ℝ) := by
    rw [profile_fine_mass,div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast ((hG w).mp hw).2 b) (inv_nonneg.mpr (Nat.cast_nonneg _))
  have hSize : L≤-Real.log ((J:ℝ)/(N:ℝ))-Real.log K := by
    simpa only [Real.log_div (show (J:ℝ)≠0 by exact_mod_cast hJ.ne') (show (N:ℝ)≠0 by exact_mod_cast hN.ne'), neg_sub] using hLM
  have hSum := mixed_path_lower_bound (p:=obsWeight Q v) (fun _=>ENNReal.toReal_nonneg)
    (j:=empiricalJoint) empirical_nonneg (empirical_total hN) G
    L ((J:ℝ)/(N:ℝ)) (div_pos (Nat.cast_pos.mpr hJ) (Nat.cast_pos.mpr hN)) K hK
    (fun w hw=>⟨profileCoarse w,((hG w).mp hw).1,profile_coarse_support w⟩) hCap hSize
  have hEmp : (fun a b=>∑ w,obsWeight Q v w * empiricalJoint w a b)=joint P f g :=
    funext fun a=>funext fun b=>empirical_mixture_eq hN Q v hv P f g hf hg h a b
  rw [hEmp] at hSum
  have hSub : U⊆v ⁻¹' (↑G:Set (Fin N→A×B)) := fun x hx=>(hG (v x)).mpr (hLists x hx)
  have hM : Q.real (v ⁻¹' (↑G:Set (Fin N→A×B)))=∑ w∈G,obsWeight Q v w := by
    let p (w : Fin N→A×B) := decide (w∈G)
    have hP := weight_of_finite_preimage Q v hv p true
    simp only [p,decide_eq_true_eq] at hP
    have hset : (p ∘ v) ⁻¹' {true}=v ⁻¹' (↑G:Set (Fin N→A×B)) := by ext x; simp [p]
    change (Q ((p ∘ v) ⁻¹' {true})).toReal = _ at hP
    rw [hset] at hP
    change (Q (v ⁻¹' (↑G:Set (Fin N→A×B)))).toReal=_
    rw [hP]
    calc
      _ = ∑ w ∈ Finset.univ.filter (fun w=>w∈G),obsWeight Q v w := (Finset.sum_filter _ _).symm
      _ = _ := by
        have hE : (Finset.univ.filter (fun w=>w∈G))=G := by
          ext w
          simp
        rw [hE]
  exact (mul_le_mul_of_nonneg_right ((measureReal_mono hSub).trans_eq hM) hL).trans hSum

end MultiplicativeConvolutions.StationaryPathEntropyBound
