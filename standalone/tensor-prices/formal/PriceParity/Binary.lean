module
public import PriceParity.Reconstruct

@[expose] public section

/-!
# Characteristic two

All structural inputs are discharged. The only remaining condition,
scalar detection, is available here for spanning prime-field readouts.
-/

namespace PhasePrices.Parity

noncomputable section
open Finset Module Submodule

universe u

variable {K : Type u} {I J : Type*} [Field K] [Fintype I] [Fintype J] [Nonempty J]
    {U X Y Z : Type u} [AddCommGroup U] [Module K U]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [AddCommGroup Z] [Module K Z] {L : J → I → K}

section
variable [CharP K 2] (hd : ScalarDetection L) {x y : States L} {m : ℕ}
include hd

theorem even_char_power (hm : 0 < m) :
    m • x = m • y ↔ if Even m then 2 • x = 2 • y else x = y :=
  power_iff hd (hyper_cancel L) (matching_law L) hm

theorem even_char_cycle (hm : 0 < m) (v : ℕ → States L) (hp : ∀ i, v (i+m) = v i) :
    (∀ i, x+v i = y+v (i+1)) ↔ ∀ i, x+v (i+1) = y+v i :=
  cycle_iff hd (hyper_cancel L) (matching_law L) hm v hp

theorem even_char_repeat : RepeatLaw (States L) := repeat_law hd (hyper_cancel L)

end

section

variable {M : J → I → ZMod 2} (hd : Function.Injective (LinearMap.pi (read (X := ZMod 2) M)))
    {x y : States M} {m : ℕ}
include hd

theorem binary_power (hm : 0 < m) :
    m • x = m • y ↔ if Even m then 2 • x = 2 • y else x = y :=
  even_char_power (prime_detection hd) hm

theorem binary_cycle (hm : 0 < m) (v : ℕ → States M) (hp : ∀ i, v (i+m) = v i) :
    (∀ i, x+v i = y+v (i+1)) ↔ ∀ i, x+v (i+1) = y+v i :=
  even_char_cycle (prime_detection hd) hm v hp

end


end
end PhasePrices.Parity
