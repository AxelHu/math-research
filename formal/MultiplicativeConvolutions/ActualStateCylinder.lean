import MultiplicativeConvolutions.RenewalMarkovLaw
import MultiplicativeConvolutions.CompactSubsystemCoding

/-! The signed physical state and affine representation of a product
cylinder at any positive depth, with arbitrary incoming delays. -/
noncomputable section
namespace MultiplicativeConvolutions.ActualStateCylinder
open MultiplicativeConvolutions.FirstClockCut
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.RenewalCutSemigroup
open MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.CompactSubsystemCoding

variable {I : Type*} {n : I→ℕ} {E : I→Set ℝ}
  (s : ∀ i,Fin (n i)→ℝ) {a : ℝ} (ha : 0<a) (hA : ∀ i j,a≤clockDuration (s i) j)

theorem advance_retains_overshoot (B : I→ℝ)
    (hB : ∀ i j,clockDuration (s i) j≤B i) (c : State I)
    (hc : ∀ i,(c i).1≤B i) {t : ℝ} (ht : 0≤t) (x : Path n) (i : I) :
    0≤(advance s ha hA t c x i).1 ∧ (advance s ha hA t c x i).1≤B i :=
  advance_overshoot _ ha (hA i) (hB i) (x i) (hc i) ht

theorem advance_retains_physical_magnitude (hs : ∀ i j,0< |s i j|) (c : State I)
    (hc : ∀ i,|(c i).2|=Real.exp (-(c i).1)) (t : ℝ) (x : Path n) (i : I) :
    |(advance s ha hA t c x i).2|=Real.exp (-(advance s ha hA t c x i).1) := by
  simp only [advance,abs_mul,abs_of_pos (Real.exp_pos _),hc,prefix_abs_slope _ (hs i)]
  rw [←Real.exp_add,←Real.exp_add]
  congr 1
  ring

theorem affine_original_state_identity (C : ∀ i,CodingData (E i) (n i))
    (p : ∀ i,Fin (n i)→ℝ) (hC : ∀ i j z,((C i).S j).map z=p i j+s i j*z)
    (c : State I) (t : ℝ) (x : Path n) :
    (fun i=>(c i).2*(C i).code (x i)) =
      (fun i=>(c i).2*wordMap (C i).S (stateCut s ha hA t c x i) (x i) 0+
        Real.exp (-t)*(advance s ha hA t c x i).2*(C i).code (unused s ha hA t c x i)) := by
  funext i
  let j := stateCut s ha hA t c x i
  have H := code_at_prefix (C i) (x i) j
  have hh := prefix_affine (C i) (p i) (s i) (hC i) (x i) j
    ((C i).code (fun k=>x i (j+k))) 0
  change (c i).2*(C i).code (x i) =
    (c i).2*wordMap (C i).S j (x i) 0+
      Real.exp (-t)*(Real.exp t*(c i).2*prefixSlope (s i) (x i) j)*
        (C i).code (fun k=>x i (j+k))
  rw [H,hh]
  have hscale : Real.exp (-t)*Real.exp t=1 := by rw [←Real.exp_add,neg_add_cancel,Real.exp_zero]
  simp only [←mul_assoc,hscale,one_mul]
  ring

end MultiplicativeConvolutions.ActualStateCylinder
