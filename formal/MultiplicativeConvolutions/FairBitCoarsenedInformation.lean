import MultiplicativeConvolutions.BinaryObservationGap
import MultiplicativeConvolutions.FiniteObservationCoarsening
import MultiplicativeConvolutions.FiniteMaximumAgreement

/-! The usual fine-observation information lower bound for a fair
selector follows by coarsening to a single separating event. -/
noncomputable section
namespace MultiplicativeConvolutions.FairBitCoarsenedInformation

open Set Real
open MultiplicativeConvolutions.BinaryObservationGap
open MultiplicativeConvolutions.FiniteObservationCoarsening
open MultiplicativeConvolutions.FiniteMaximumAgreement
open MultiplicativeConvolutions.FiniteEntropyChain
open MultiplicativeConvolutions.FiniteEntropyComparison
open MultiplicativeConvolutions.FiniteEntropyConditioning
open scoped Classical BigOperators

def bernoulliWeight (p : ℝ) (b : Bool) : ℝ := if b then p else 1-p

theorem entropy_bernoulliWeight (p : ℝ) :
    entropy (bernoulliWeight p)=binEntropy p := by
  unfold entropy
  rw [Fintype.sum_bool]
  simp only [bernoulliWeight,if_true,Bool.false_eq_true,if_false,entropyTerm,
    binEntropy_eq_negMulLog_add_negMulLog_one_sub,Real.negMulLog]

variable {A : Type*} [Fintype A]

def fairBitJoint (p q : A→ℝ) (a : A) (b : Bool) : ℝ := (if b then p a else q a)/2

def fairBitInformation (p q : A→ℝ) : ℝ :=
  Real.log 2 - conditionalEntropy (fairBitJoint p q)

theorem entropy_half (A' : Type*) [Fintype A'] (p q : A'→ℝ)
    (hp : ∀ a,0≤p a) (hq : ∀ a,0≤q a) (hp₁ : ∑ a,p a=1) (hq₁ : ∑ a,q a=1) :
    fairBitInformation p q=entropy (fun a=>(p a+q a)/2)-(entropy p+entropy q)/2 := by
  let j := fairBitJoint p q
  have hj (a : A') (b : Bool) : 0≤j a b := by
    cases b
    · exact div_nonneg (hq a) (by norm_num)
    · exact div_nonneg (hp a) (by norm_num)
  let J (b : Bool) (a : A') := j a b
  have hM (a : A') : marginal j a=(p a+q a)/2 := by
    unfold marginal j
    rw [Fintype.sum_bool]
    unfold fairBitJoint
    simp
    ring
  have hBit (b : Bool) : marginal J b=1/2 := by
    cases b <;> simp [J,j,fairBitJoint,marginal,div_eq_mul_inv,←Finset.sum_mul,hp₁,hq₁]
  have hTrue : FiniteEntropyChain.cond J true=p := by
    funext a
    unfold FiniteEntropyChain.cond
    rw [hBit]
    change (p a/2)/(1/2)=p a
    ring
  have hFalse : FiniteEntropyChain.cond J false=q := by
    funext a
    unfold FiniteEntropyChain.cond
    rw [hBit]
    change (q a/2)/(1/2)=q a
    ring
  have hB : entropy (marginal J)=Real.log 2 := by
    have E : marginal J=bernoulliWeight (1/2) := by
      funext b
      rw [hBit]
      cases b <;> norm_num [bernoulliWeight]
    rw [E,entropy_bernoulliWeight]
    exact Real.binEntropy_eq_log_two.mpr (by norm_num)
  have hC : conditionalEntropy J=(entropy p+entropy q)/2 := by
    unfold conditionalEntropy
    rw [Fintype.sum_bool,hBit,hBit,hTrue,hFalse]
    ring
  have E := entropy_joint_chain j hj
  have F := entropy_joint_chain J (fun b a=>hj a b)
  rw [flipped_joint_entropy_eq] at F
  change entropy (fun a : A'×Bool=>j a.1 a.2)=entropy (marginal J)+conditionalEntropy J at F
  change entropy (fun a : A'×Bool=>j a.1 a.2)=entropy (marginal j)+conditionalEntropy j at E
  rw [hB,hC] at F
  rw [show marginal j=(fun a=>(p a+q a)/2) from funext hM] at E
  change Real.log 2-conditionalEntropy j=_
  exact by linarith only [E,F]

theorem fairBit_binaryInformation (p q : ℝ) (hp : p∈Icc (0:ℝ) 1) (hq : q∈Icc (0:ℝ) 1) :
    fairBitInformation (bernoulliWeight p) (bernoulliWeight q)=binaryMixtureGap p q := by
  have hh (x : ℝ) (hx : x∈Icc (0:ℝ) 1) (b : Bool) : 0≤bernoulliWeight x b := by
    cases b
    · exact sub_nonneg.mpr hx.2
    · exact hx.1
  have h1 (x : ℝ) : ∑ b,bernoulliWeight x b=1 := by
    rw [Fintype.sum_bool]
    simp [bernoulliWeight]
  rw [entropy_half Bool _ _ (hh p hp) (hh q hq) (h1 p) (h1 q)]
  have hEq : (fun b=>(bernoulliWeight p b+bernoulliWeight q b)/2)=bernoulliWeight ((p+q)/2) := by
    funext b
    cases b
    · change ((1-p)+(1-q))/2=1-(p+q)/2
      ring
    · rfl
  rw [hEq,entropy_bernoulliWeight,entropy_bernoulliWeight,entropy_bernoulliWeight]
  rfl

theorem selectedMass (p : A→ℝ) (S : Finset A) (h₁ : ∑ a,p a=1) (b : Bool) :
    (∑ a,if b=decide (a∈S) then p a else 0)=bernoulliWeight (∑ a∈S,p a) b := by
  have hSel : (∑ a,if a∈S then p a else 0)=∑ a∈S,p a := by
    have hE : Finset.univ.filter (fun a=>a∈S)=S := by ext a; simp
    rw [←hE,Finset.sum_filter]
    simp only [hE]
  cases b
  · have hTotal : (∑ a,if a∉S then p a else 0)+(∑ a∈S,p a)=∑ a,p a := by
      rw [←hSel,←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro a _
      by_cases ha : a∈S <;> simp [ha]
    have hEq (a : A) : (if false=decide (a∈S) then p a else 0)=(if a∉S then p a else 0) := by
      by_cases ha : a∈S <;> simp [ha]
    simp_rw [hEq]
    change _=1-(∑ a∈S,p a)
    linarith only [hTotal,h₁]
  · have hEq (a : A) : (if true=decide (a∈S) then p a else 0)=(if a∈S then p a else 0) := by
      by_cases ha : a∈S <;> simp [ha]
    simpa only [hEq,bernoulliWeight,if_true] using hSel

theorem fairBitInformation_nonzero_gap {δ : ℝ} (hδ : 0<δ) :
    ∃ c : ℝ,0<c ∧ ∀ (p q : A→ℝ), (∀ a,0≤p a) → (∀ a,0≤q a) →
      (∑ a,p a=1) → (∑ a,q a=1) → δ≤remainderMass p q → c≤fairBitInformation p q := by
  obtain ⟨c,hc,hGap⟩ := uniform_binaryMixtureGap hδ
  refine ⟨c,hc,?_⟩
  intro p q hp hq hp₁ hq₁ hRem
  let S := Finset.univ.filter (fun a=>q a≤p a)
  let a₀ := ∑ a∈S,p a
  let b₀ := ∑ a∈S,q a
  have hAB : remainderMass p q=a₀-b₀ := remainderMass_detectingLabels p q
  have ha : a₀∈Icc (0:ℝ) 1 := ⟨Finset.sum_nonneg (fun a _=>hp a),
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun a _ _=>hp a)).trans_eq hp₁⟩
  have hb : b₀∈Icc (0:ℝ) 1 := ⟨Finset.sum_nonneg (fun a _=>hq a),
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun a _ _=>hq a)).trans_eq hq₁⟩
  have hh : δ≤|a₀-b₀| := by rw [←hAB,abs_of_nonneg (remainderMass_nonneg p q)]; exact hRem
  have hJF (a b) : 0≤fairBitJoint p q a b := by cases b; exact div_nonneg (hq a) (by norm_num); exact div_nonneg (hp a) (by norm_num)
  have hD := conditionalEntropy_le_coarsen (fairBitJoint p q) hJF (fun x=>decide (x∈S))
  have hQ : coarsenJoint (fairBitJoint p q) (fun x=>decide (x∈S))=
      fairBitJoint (bernoulliWeight a₀) (bernoulliWeight b₀) := by
    funext x b
    cases b
    · unfold coarsenJoint fairBitJoint
      simp only [Bool.false_eq_true,if_false]
      rw [←selectedMass q S hq₁ x]
      simp only [div_eq_mul_inv,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      split <;> simp_all
    · unfold coarsenJoint fairBitJoint
      simp only [if_true]
      rw [←selectedMass p S hp₁ x]
      simp only [div_eq_mul_inv,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      split <;> simp_all
  rw [hQ] at hD
  calc
    c ≤ binaryMixtureGap a₀ b₀ := hGap a₀ ha b₀ hb hh
    _ = fairBitInformation (bernoulliWeight a₀) (bernoulliWeight b₀) := (fairBit_binaryInformation a₀ b₀ ha hb).symm
    _ ≤ fairBitInformation p q := sub_le_sub_left hD _

end MultiplicativeConvolutions.FairBitCoarsenedInformation
