import ConditionalPowers.ActualPastLaw
import ConditionalPowers.ClockFrames
import Mathlib.Tactic
noncomputable section
open MeasureTheory Set
namespace ConditionalPowers.RelativeChildRead
open OrdinaryStop TransferStops BernoulliPrepend ClockComposition ClockFrames
variable {I:Type*} {A:I→Type*}

/-- On a fixed realized parent the true relative child word and every
mark attached to it are functions of the next *ordinary* full word.
The completion is used only to define this function on impossible words;
no letter after the actual next stop affects it. -/
theorem factors (d:∀ i,A i→ℝ) (a j:ℝ) (hj:0≤j) (N K:I→ℕ)
    (hN:∀ i x,a≤elapsed (d i) x (N i)) (hK:∀ i x,a+j≤elapsed (d i) x (K i))
    (pad:∀ i,A i) (z:Addr A) :
    let W:=read d (fun _=>a) N hN pad
    let W':=read d (fun _=>a+j) K hK pad
    let k:=fun i=>(W z i).1.val
    let r:=fun i=>elapsed (d i) (z i) (k i)-a
    ∀ (N₁:I→ℕ) (h₁:∀ i x,j-r i≤elapsed (d i) x (N₁ i)),
    let V:=read d (fun i=>j-r i) N₁ h₁ pad
    ∃ f:Words A K→Words A N₁,∀ x:Addr A,W x=W z → f (W' x)=V (ActualPastLaw.tail k x) := by
  intro W W' k r N₁ h₁ V
  refine ⟨fun w=>V (ActualPastLaw.tail k (complete K pad w)),?_⟩
  intro x hx
  funext i
  let k':ℕ:=(W' x i).1.val
  have hold : (W x i).1.val=k i := congrArg (fun w:Words A N=>(w i).1.val) hx
  have hlen : k i≤k' := by
    rw [←hold]
    exact Nat.find_min' (show ∃ n,a≤elapsed (d i) (x i) n from ⟨N i,hN i _⟩)
      ((le_add_of_nonneg_right hj).trans (cutIndex_hits (d i) _ _ (hK i) _))
  have hprefix : ∀ l<k i,x i l=z i l := by
    have h0 : x i∈stoppedWord (d i) a (N i) (hN i) (pad i) ⁻¹' {stoppedWord (d i) a (N i) (hN i) (pad i) (z i)} := congrFun hx i
    rw [stop_fiber] at h0
    exact fun l hl=>h0 ⟨l,hl⟩
  have hEq:=elapsed_eq_prefix (d i) (x i) (z i) (k i) hprefix
  have hc:=cutIndex_hits (d i) (a+j) (K i) (hK i) (x i)
  change a+j≤elapsed (d i) (x i) k' at hc
  have hs:=elapsed_add (d i) (x i) (k i) (k'-k i)
  rw [Nat.add_sub_of_le hlen,hEq] at hs
  have hhit : j-r i≤elapsed (d i) (drop (x i) (k i)) (k'-k i) := by dsimp [r];linarith
  have hl:cutIndex (d i) (j-r i) (N₁ i) (h₁ i) (drop (x i) (k i))≤k'-k i :=
    Nat.find_min' (show ∃ n,j-r i≤elapsed (d i) (drop (x i) (k i)) n from ⟨N₁ i,h₁ i _⟩) hhit
  let y:=ActualPastLaw.tail k x i
  let y':=ActualPastLaw.tail k (complete K pad (W' x)) i
  apply (Iff.of_eq (congrArg (y'∈·) (stop_fiber (d i) (j-r i) (N₁ i) (h₁ i) (pad i) y))).mpr
  intro l
  have hlt : k i+l.val<k' := by have he:l.val<cutIndex (d i) (j-r i) (N₁ i) (h₁ i) y:=l.isLt;dsimp [y,ActualPastLaw.tail] at he;omega
  exact realized_word_agrees (d i) _ (K i) (hK i) (pad i) (x i) _ hlt
#print axioms factors
end ConditionalPowers.RelativeChildRead
