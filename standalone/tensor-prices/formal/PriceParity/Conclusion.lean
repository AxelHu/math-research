module
public import PriceParity.Opposite

@[expose] public section

/-!
# Power parity and cycle reversal in arbitrary characteristic

For fixed scalar readouts these conclusions only require scalar
second-difference detection. In prime fields injectivity of the
readout map supplies it. The phases are circle-valued throughout.
-/

namespace PhasePrices.Parity

noncomputable section
open Finset Module Submodule

universe u

variable {K : Type u} {I J : Type*} [Field K] [Fintype I] [Fintype J] [Nonempty J]
    {U X Y Z : Type u} [AddCommGroup U] [Module K U]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [AddCommGroup Z] [Module K Z] {L : J → I → K}

variable {x y z : States L} {m : ℕ}

theorem odd_repeat (hd : ScalarDetection L) (ho : (2 : K) ≠ 0)
    (h : x+z+z=y+z) : x+z=y := by
  obtain ⟨p⟩ := present z
  apply odd_cancel_quad hd ho p.hq
  exact cancel_nonlinear p h

theorem phase_repeat (hd : ScalarDetection L) : RepeatLaw (States L) := by
  by_cases ho : (2 : K) = 0
  · have : CharP K 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by simpa using ho)
    exact even_char_repeat hd
  exact fun _ _ _ h => odd_repeat hd ho h

theorem phase_double (hd : ScalarDetection L) : DoubleLaw (States L) := by
  by_cases ho : (2 : K) = 0
  · have : CharP K 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by simpa using ho)
    exact double_law hd (hyper_cancel L) (matching_law L)
  exact odd_char_double hd ho

theorem phase_power (hd : ScalarDetection L) (hm : 0 < m) :
    m • x = m • y ↔ if Even m then 2 • x = 2 • y else x = y := by
  by_cases ho : (2 : K) = 0
  · have : CharP K 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by simpa using ho)
    exact even_char_power hd hm
  split
  · refine ⟨phase_double hd m hm x y,fun h => ?_⟩
    obtain ⟨k,rfl⟩ := ‹Even m›
    rw [← two_mul,mul_nsmul,mul_nsmul,h]
  refine ⟨fun h => ?_,fun h => by rw [h]⟩
  obtain ⟨k,rfl⟩ := Nat.not_even_iff_odd.mp ‹¬ Even m›
  by_cases h₀ : k = 0
  · simpa [h₀] using h
  have hdbl := phase_double hd _ hm _ _ h
  have he : (2*k) • x = (2*k) • y := by rw [mul_nsmul,mul_nsmul,hdbl]
  rw [succ_nsmul',succ_nsmul',← he] at h
  have hr := (phase_repeat hd).collapse (by omega : 0 < 2*k) h
  have hk := odd_repeat (x := 0) (y := y) (z := x) hd ho (by rw [zero_add]; exact hr)
  simpa using hk

theorem phase_cycle (hd : ScalarDetection L) (hm : 0 < m) (v : ℕ → States L)
    (hp : ∀ i, v (i+m) = v i) :
    (∀ i, x+v i = y+v (i+1)) ↔ ∀ i, x+v (i+1) = y+v i := by
  have hr := phase_repeat hd
  have hpw := phase_double hd
  exact ⟨fun h => reverse_cycle hr hpw hm v hp h,
    fun h i => (reverse_cycle hr hpw hm v hp (fun j => (h j).symm) i).symm⟩

section
variable {p : ℕ} [Fact p.Prime] {M : J → I → ZMod p}
    (hd : Function.Injective (LinearMap.pi (read (X := ZMod p) M))) {a b : States M}

include hd

theorem prime_power (hm : 0 < m) :
    m • a = m • b ↔ if Even m then 2 • a = 2 • b else a = b :=
  phase_power (prime_detection hd) hm

theorem prime_cycle (hm : 0 < m) (v : ℕ → States M) (hp : ∀ i, v (i+m) = v i) :
    (∀ i, a+v i = b+v (i+1)) ↔ ∀ i, a+v (i+1) = b+v i :=
  phase_cycle (prime_detection hd) hm v hp

end


end
end PhasePrices.Parity
