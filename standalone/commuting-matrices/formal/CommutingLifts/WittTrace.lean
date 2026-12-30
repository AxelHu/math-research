module
public import CommutingLifts.WittMatrix
public import CommutingLifts.Refinement

/-!
# Trace data from a character on the length-two Witt ring
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace WittCoordinates

open Multiplier

variable {K μ : Type*} [Field K] [CharP K 2] [CommGroup μ]

def teich (x : K) : WTwo 2 K :=
  TruncatedWittVector.mk 2 (fun i => if i = 0 then x else 0)

def shift (x : K) : WTwo 2 K :=
  TruncatedWittVector.mk 2 (fun i => if i = 0 then 0 else x)

omit [CharP K 2] in
lemma ext {x y : WTwo 2 K}
    (hr : residue 2 K x = residue 2 K y) (hs : second x = second y) : x = y := by
  apply TruncatedWittVector.ext
  rw [Fin.forall_fin_two]
  exact ⟨hr,hs⟩

omit [CharP K 2] in
lemma res_teich (x : K) : residue 2 K (teich x) = x := rfl
omit [CharP K 2] in
lemma res_shift (x : K) : residue 2 K (shift x) = 0 := rfl
omit [CharP K 2] in
lemma snd_teich (x : K) : second (teich x) = 0 := rfl
omit [CharP K 2] in
lemma snd_shift (x : K) : second (shift x) = x := rfl

lemma shift_add (x y : K) : shift (x+y) = shift x + shift y := by
  apply ext
  · rw [map_add,res_shift,res_shift,res_shift,add_zero]
  · rw [second_add,snd_shift,snd_shift,snd_shift,res_shift,zero_mul,add_zero]

lemma teich_add (x y : K) : teich (x+y) = teich x + teich y + shift (x*y) := by
  apply ext
  · simp only [map_add,res_shift,res_teich,add_zero]
  · simp only [second_add,snd_shift,snd_teich,map_add,res_teich,res_shift,zero_add,
      mul_zero,CharTwo.add_self_eq_zero]

lemma twice (x : WTwo 2 K) : x+x = shift (residue 2 K x ^ 2) := by
  apply ext
  · rw [map_add,res_shift,CharTwo.add_self_eq_zero]
  · rw [second_twice,snd_shift]

/-- Restrict an actual additive character of the length-two ring.
Only its restriction to the kernel needs to be Frobenius invariant. -/
def traceData (τ : WTwo 2 K → μ)
    (hτ : ∀ x y, τ (x+y) = τ x * τ y)
    (hF : ∀ x, τ (shift (x^2)) = τ (shift x)) : TraceData K μ where
  psi x := τ (shift x)
  tau x := τ (teich x)
  psi_add x y := by rw [shift_add,hτ]
  psi_sq := hF
  tau_add x y := by rw [teich_add,hτ,hτ]

lemma traceData_twice (τ : WTwo 2 K → μ)
    (hτ : ∀ x y, τ (x+y) = τ x * τ y)
    (hF : ∀ x, τ (shift (x^2)) = τ (shift x)) (x : WTwo 2 K) :
    τ (x+x) = (traceData τ hτ hF).psi (residue 2 K x) := by
  rw [twice,hF]
  rfl

end WittCoordinates

end
end CommutingLifts
