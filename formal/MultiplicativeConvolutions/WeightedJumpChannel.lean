import MultiplicativeConvolutions.SelectedPairJumpChain
import MultiplicativeConvolutions.FairBitNesting

/-! A coupling of two copies of the stopped-prefix law followed by
a fair selector has that original law exactly. For nested observations
an average lower bit increment thus bounds the jump mass by the true
prefix information increment. -/
noncomputable section
namespace MultiplicativeConvolutions.WeightedJumpChannel
open MultiplicativeConvolutions.FiniteEntropyChain
open MultiplicativeConvolutions.FiniteEntropyComparison
open MultiplicativeConvolutions.FairBitCoarsenedInformation
open MultiplicativeConvolutions.FairBitNesting
open MultiplicativeConvolutions.SelectedPairJumpChain
open scoped Classical BigOperators

variable {W S F C : Type*} [Fintype W] [Fintype S] [Fintype F] [Fintype C]

def pairSelect (ab : W×W) (i : Bool) : W := if i then ab.1 else ab.2

theorem selected_marginal (p : W→ℝ) (P : W→W→ℝ)
    (h₁ : ∀ a,(∑ b,P a b)=p a) (h₂ : ∀ b,(∑ a,P a b)=p b) :
    pushWeight (fun a : (W×W)×Bool=>P a.1.1 a.1.2/2) (fun a=>pairSelect a.1 a.2)=p := by
  funext w
  unfold pushWeight pairSelect
  rw [Finset.sum_filter,Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,Bool.false_eq_true,if_false,if_true,Finset.sum_add_distrib]
  have hOne (a b : W) :
      (if b=w then P a b/2 else 0)=(if b=w then P a b else 0)/2 := by
    split <;> simp
  simp only [hOne]
  have hA (a : W) : (∑ b,if b=w then P a b else 0)=P a w := by
    rw [Finset.sum_eq_single w]
    · simp
    · intro b _ h
      simp [h]
    · simp
  simp only [div_eq_mul_inv,←Finset.sum_mul,hA,h₂]
  rw [Finset.sum_eq_single w]
  · simp only [if_true]
    rw [←Finset.sum_mul,h₁]
    ring
  · intro a _ h
    simp [h]
  · simp

def channelInformation {L : Type*} [Fintype L] (p : W→ℝ) (K : W→L→ℝ) : ℝ :=
  entropy (fun l=>∑ w,p w*K w l)-∑ w,p w*entropy (K w)

def jumpChannelGain (K : S→W→F→ℝ) (c : S→F→C) (ab : W×W) : ℝ :=
  ∑ i,(fairBitInformation (K i ab.1) (K i ab.2)-
    fairBitInformation (pushWeight (K i ab.1) (c i)) (pushWeight (K i ab.2) (c i)))

set_option maxHeartbeats 1300000 in
theorem weighted_jump_channel_bound (p : W→ℝ) (P : W→W→ℝ)
    (hP : ∀ a b,0≤P a b)
    (h₁ : ∀ a,(∑ b,P a b)=p a) (h₂ : ∀ b,(∑ a,P a b)=p b)
    (K : S→W→F→ℝ) (hK : ∀ i w f,0≤K i w f) (hKM : ∀ i w,∑ f,K i w f=1)
    (c : S→F→C) (Jumps : Finset (W×W))
    (κ : ℝ) (hJump : ∀ ab∈Jumps,κ≤jumpChannelGain K c ab) :
    (∑ ab∈Jumps,P ab.1 ab.2)*κ≤
      ∑ i,(channelInformation p (K i)-channelInformation p (fun w=>pushWeight (K i w) (c i))) := by
  have hN (ab) : 0≤jumpChannelGain K c ab := by
    exact Finset.sum_nonneg fun i _=>sub_nonneg.mpr
      (fair_bit_information_monotone (K i ab.1) (K i ab.2) (hK i ab.1) (hK i ab.2) (c i))
  have hI (i : S) :
      (∑ ab : W×W,P ab.1 ab.2 *
        (fairBitInformation (K i ab.1) (K i ab.2)-
          fairBitInformation (pushWeight (K i ab.1) (c i)) (pushWeight (K i ab.2) (c i))))≤
      channelInformation p (K i)-channelInformation p (fun w=>pushWeight (K i w) (c i)) := by
    have hh := weighted_pair_bit_increment (fun ab : W×W=>P ab.1 ab.2) (fun ab=>hP ab.1 ab.2)
      pairSelect (K i) (hK i) (hKM i) (c i)
    simp only [pairSelect,if_true,Bool.false_eq_true,if_false,channelInformation] at hh ⊢
    exact (selected_marginal p P h₁ h₂) ▸ hh
  calc
    _ = ∑ ab∈Jumps,P ab.1 ab.2*κ := Finset.sum_mul _ _ _
    _ ≤ ∑ ab∈Jumps,P ab.1 ab.2*jumpChannelGain K c ab :=
      Finset.sum_le_sum fun ab hab=>mul_le_mul_of_nonneg_left (hJump ab hab) (hP _ _)
    _ ≤ ∑ ab : W×W,P ab.1 ab.2*jumpChannelGain K c ab :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun ab _ _=>mul_nonneg (hP _ _) (hN ab))
    _ ≤ _ := by
      unfold jumpChannelGain
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun i _=>hI i

end MultiplicativeConvolutions.WeightedJumpChannel
