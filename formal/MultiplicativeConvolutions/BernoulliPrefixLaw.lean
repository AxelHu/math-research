import MultiplicativeConvolutions.UniformSubsystemLaw

/-! Exact fresh-tail law with arbitrary symbol weights, not only the
uniform subdivision law. Prepending a word multiplies every measurable
tail event's mass by the product of the word's symbol masses. -/
noncomputable section
namespace MultiplicativeConvolutions.BernoulliPrefixLaw
open Filter Set Topology MeasureTheory MeasureTheory.Measure Finset
open MultiplicativeConvolutions.UniformSubsystemLaw
open scoped ENNReal

variable {m : ℕ}
local instance (p : Prop) : Decidable p := Classical.propDecidable p

abbrev law (μ : Measure (Fin m)) [IsProbabilityMeasure μ] : Measure (ℕ→Fin m) :=
  Measure.infinitePi (fun _ : ℕ=>μ)

theorem mixture_singletons (μ : Measure (Fin m)) (T : Set (Fin m)) :
    ∑ j : Fin m,(if j∈T then μ {j} else 0)=μ T := by
  classical
  rw [←Finset.sum_filter]
  apply (sum_measure_singleton (μ:=μ) (s:=univ.filter fun j=>j∈T)).trans
  congr 1
  ext j
  simp

theorem head_tail (μ : Measure (Fin m)) [IsProbabilityMeasure μ] :
    law μ=∑ j : Fin m,μ {j} • (law μ).map (prepend j) := by
  classical
  symm
  apply eq_infinitePi
  intro S T hT
  have hMeas : MeasurableSet (Set.pi (S:Set ℕ) T) :=
    MeasurableSet.pi (Finset.countable_toSet S) (fun i _=>hT i)
  rw [Measure.finset_sum_apply _ _]
  let B := ∏ n∈S.erase 0,μ (T n)
  have H (j : Fin m) :
      (μ {j} • (law μ).map (prepend j)) (Set.pi (S:Set ℕ) T) =
      (if 0∈S → j∈T 0 then μ {j} else 0)*B := by
    rw [smul_apply,smul_eq_mul,map_apply (prepend_measurable j) hMeas,preimage_prepend_pi]
    by_cases hd : 0∈S → j∈T 0
    · rw [if_pos hd,if_pos hd,infinitePi_pi _ (fun n _=>hT (n+1)),tail_prod S (fun n=>μ (T n))]
    · rw [if_neg hd,if_neg hd,measure_empty,mul_zero,zero_mul]
  simp only [H,←Finset.sum_mul]
  by_cases H0 : 0∈S
  · simp only [H0,true_implies,mixture_singletons,B]
    exact Finset.mul_prod_erase S (fun n=>μ (T n)) H0
  · simp only [H0,false_implies,if_true,Finset.erase_eq_of_notMem H0,B]
    have hSum : ∑ j : Fin m,μ {j}=1 := by
      simpa only [Set.mem_univ,if_true,measure_univ] using mixture_singletons μ (univ:Set (Fin m))
    rw [hSum,one_mul]

def tail (x : ℕ→Fin m) (n : ℕ) : Fin m := x (n+1)

theorem measurable_tail : Measurable (tail : (ℕ→Fin m)→(ℕ→Fin m)) :=
  measurable_pi_lambda _ (fun i => measurable_pi_apply (i+1))

theorem image_prepend (a : Fin m) (A : Set (ℕ→Fin m)) :
    prepend a '' A={x | x 0=a} ∩ (tail ⁻¹' A) := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨rfl,hy⟩
  · intro hx
    refine ⟨tail x,hx.2,funext fun n=>?_⟩
    cases n with
    | zero => exact hx.1.symm
    | succ n => rfl

theorem measurable_image_prepend (a : Fin m) {A : Set (ℕ→Fin m)} (hA : MeasurableSet A) :
    MeasurableSet (prepend a '' A) := by
  rw [image_prepend]
  exact ((measurable_pi_apply 0) (measurableSet_singleton a)).inter (measurable_tail hA)

theorem preimage_prepend_image (a b : Fin m) (A : Set (ℕ→Fin m)) :
    prepend a ⁻¹' (prepend b '' A)=if a=b then A else ∅ := by
  rw [image_prepend]
  ext x
  change (a=b ∧ x∈A) ↔ _
  by_cases h : a=b <;> simp [h]

theorem mass_prepend_image (μ : Measure (Fin m)) [IsProbabilityMeasure μ]
    (a : Fin m) {A : Set (ℕ→Fin m)} (hA : MeasurableSet A) :
    law μ (prepend a '' A)=μ {a}*law μ A := by
  classical
  have H := congrArg (fun ν : Measure (ℕ→Fin m)=>ν (prepend a '' A)) (head_tail μ)
  change law μ (prepend a '' A)=(∑ j : Fin m,μ {j} • (law μ).map (prepend j)) (prepend a '' A) at H
  rw [Measure.finset_sum_apply _ _] at H
  rw [H]
  simp only [smul_apply,smul_eq_mul,map_apply (prepend_measurable _) (measurable_image_prepend a hA),
    preimage_prepend_image]
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ a)]
  · rw [if_pos rfl]
  · intro b _ h
    simp [h]

def prependWord (w : List (Fin m)) : (ℕ→Fin m)→(ℕ→Fin m) :=
  match w with
  | [] => id
  | a::r => prepend a ∘ prependWord r

def wordMass (μ : Measure (Fin m)) (w : List (Fin m)) : ℝ≥0∞ :=
  (w.map (fun i=>μ {i})).prod

theorem measurable_image_prependWord (w : List (Fin m)) {A : Set (ℕ→Fin m)} (hA : MeasurableSet A) :
    MeasurableSet (prependWord w '' A) := by
  induction w with
  | nil => simpa [prependWord] using hA
  | cons a r ih =>
    rw [prependWord,Set.image_comp]
    exact measurable_image_prepend a ih

theorem mass_prependWord_image (μ : Measure (Fin m)) [IsProbabilityMeasure μ]
    (w : List (Fin m)) {A : Set (ℕ→Fin m)} (hA : MeasurableSet A) :
    law μ (prependWord w '' A)=wordMass μ w*law μ A := by
  induction w with
  | nil => simp [prependWord,wordMass]
  | cons a r ih =>
    rw [prependWord,Set.image_comp,mass_prepend_image μ a (measurable_image_prependWord r hA),ih]
    simp [wordMass,mul_assoc]


end MultiplicativeConvolutions.BernoulliPrefixLaw
