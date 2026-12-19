import MultiplicativeConvolutions.FiniteEntropyCapacity

/-! A finite bounded-ambiguity code loses at most log of its list
capacity in Shannon entropy. The expectation of the observed
negative log mass is the entropy of the actual pushforward law. -/
noncomputable section
namespace MultiplicativeConvolutions.FiniteEntropyComparison
open Set Finset
open MultiplicativeConvolutions.FiniteEntropyChain
open MultiplicativeConvolutions.FiniteEntropyCapacity
open scoped Classical

variable {A B : Type*} [Fintype A] [Fintype B]

theorem entropyTerm_nonneg {x : ℝ} (h0 : 0≤x) (h1 : x≤1) : 0≤entropyTerm x :=
  mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr h0) (Real.log_nonpos h0 h1)

omit [Fintype A] in
theorem cond_le_one (j : A→B→ℝ) (hj : ∀ a b,0≤j a b) (a : A) (b : B) :
    FiniteEntropyChain.cond j a b≤1 := by
  rcases (marginal_nonneg j hj a).eq_or_lt with h|h
  · simp [FiniteEntropyChain.cond,←h]
  · exact (div_le_iff₀ h).mpr (by simpa only [one_mul] using marginal_ge j hj a b)

theorem entropy_marginal_le_joint (j : A→B→ℝ) (hj : ∀ a b,0≤j a b) :
    entropy (marginal j)≤entropy (fun w : A×B=>j w.1 w.2) := by
  rw [entropy_joint_chain j hj]
  refine le_add_of_nonneg_right (Finset.sum_nonneg (fun a _=>?_))
  apply mul_nonneg (marginal_nonneg j hj a)
  exact Finset.sum_nonneg (fun b _=>entropyTerm_nonneg (cond_nonneg j hj a b) (cond_le_one j hj a b))

theorem flipped_joint_entropy_eq (j : A→B→ℝ) :
    entropy (fun w : B×A=>j w.2 w.1)=entropy (fun w : A×B=>j w.1 w.2) := by
  unfold entropy
  simp only [Fintype.sum_prod_type]
  exact Finset.sum_comm

theorem finite_encoding_loss (j : A→B→ℝ) (hj : ∀ a b,0≤j a b)
    (hMass : ∑ a,marginal j a=1) (hFlipMass : ∑ b,marginal (fun b a=>j a b) b=1)
    (s : A→Finset B) (t : B→Finset A) {K J : ℕ}
    (hs : ∀ a b,b∉s a→j a b=0) (ht : ∀ a b,a∉t b→j a b=0)
    (hK : ∀ a,(s a).card≤K) (hJ : ∀ b,(t b).card≤J) :
    entropy (marginal (fun b a=>j a b))≤entropy (marginal j)+Real.log K ∧
      entropy (marginal j)≤entropy (marginal (fun b a=>j a b))+Real.log J := by
  constructor
  · refine (entropy_marginal_le_joint (fun b a=>j a b) (fun b a=>hj a b)).trans ?_
    rw [flipped_joint_entropy_eq,entropy_joint_chain j hj]
    exact add_le_add_right (cond_entropy_le_log_of_lists j hj hMass s hs hK) _
  · refine (entropy_marginal_le_joint j hj).trans ?_
    calc
      _ = entropy (fun p : B×A=>j p.2 p.1) := (flipped_joint_entropy_eq j).symm
      _ = _ := entropy_joint_chain (fun b a=>j a b) (fun b a=>hj a b)
      _ ≤ _ := add_le_add_right
        (cond_entropy_le_log_of_lists (fun b a=>j a b) (fun b a=>hj a b) hFlipMass t
          (fun b a=>ht a b) hJ) _

def pushWeight (p : A→ℝ) (label : A→B) (b : B) : ℝ :=
  ∑ a∈Finset.univ.filter (fun a=>label a=b),p a

theorem mean_log_price_is_entropy (p : A→ℝ) (label : A→B) :
    (∑ a,p a*(-Real.log (pushWeight p label (label a))))=entropy (pushWeight p label) := by
  rw [←Finset.sum_fiberwise (Finset.univ : Finset A) label
    (fun a=>p a*(-Real.log (pushWeight p label (label a))))]
  apply Finset.sum_congr rfl
  intro b _
  calc
    _ = ∑ a∈Finset.univ.filter (fun a=>label a=b),p a*(-Real.log (pushWeight p label b)) := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [(Finset.mem_filter.mp ha).2]
    _ = entropyTerm (pushWeight p label b) := by
      rw [←Finset.sum_mul]
      unfold entropyTerm pushWeight
      ring

end MultiplicativeConvolutions.FiniteEntropyComparison
