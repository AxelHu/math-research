module
public import PriceParity.Realize

@[expose] public section

/-!
# Power parity and cycle reversal

The two independent structural inputs are stated at the level of
phase data. Matching supplies a nonsingular block pairing on the
unreduced lists and an equivalence of the quadratic pencils.
HyperCancel is cancellation of a common hyperbolic pair.
-/

namespace PhasePrices.Parity

noncomputable section
open Finset Module Submodule

universe u

variable {K : Type u} {I J : Type*} [Field K] [Fintype I] [Fintype J] [Nonempty J]
    {U X Y Z : Type u} [AddCommGroup U] [Module K U]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [AddCommGroup Z] [Module K Z] {L : J → I → K}

variable [CharP K 2] (hd : ScalarDetection L) (hc : HyperCancel L)
    (hw : Matching L) {x y : States L} {m : ℕ}

include hd hc in
theorem repeat_law : RepeatLaw (States L) :=
  fun _ _ _ h => cancel_twice hd hc h

include hd hc hw

theorem even_power_iff (hm : 0 < m) (he : Even m) :
    m • x = m • y ↔ 2 • x = 2 • y := by
  refine ⟨double_law hd hc hw m hm x y,fun h => ?_⟩
  obtain ⟨k,rfl⟩ := he
  rw [← two_mul,mul_nsmul,mul_nsmul,h]

theorem odd_power_iff (ho : Odd m) : m • x = m • y ↔ x = y := by
  refine ⟨fun h => ?_,fun he => by rw [he]⟩
  obtain ⟨k,rfl⟩ := ho
  by_cases h₀ : k = 0
  · simpa [h₀] using h
  have hdbl := double_law hd hc hw _ (Nat.succ_pos _) _ _ h
  have hu := Under.of_power (Nat.succ_pos _) h
  have he : (2*k) • x = (2*k) • y := by rw [mul_nsmul,mul_nsmul,hdbl]
  rw [succ_nsmul',succ_nsmul',← he] at h
  have hr := (repeat_law hd hc).collapse (by omega : 0 < 2*k) h
  have hk := cancel_context (x := 0) hd hc hu (by rw [zero_add]; exact hr)
  simpa using hk

theorem power_iff (hm : 0 < m) :
    m • x = m • y ↔ if Even m then 2 • x = 2 • y else x = y := by
  split
  · exact even_power_iff hd hc hw hm ‹_›
  exact odd_power_iff hd hc hw (Nat.not_even_iff_odd.mp ‹_›)

theorem cycle_iff (hm : 0 < m) (v : ℕ → States L) (hp : ∀ i, v (i+m) = v i) :
    (∀ i, x+v i = y+v (i+1)) ↔ ∀ i, x+v (i+1) = y+v i := by
  have hr := repeat_law hd hc
  have hpw := double_law hd hc hw
  exact ⟨fun h => reverse_cycle hr hpw hm v hp h,
    fun h i => (reverse_cycle hr hpw hm v hp (fun j => (h j).symm) i).symm⟩


end
end PhasePrices.Parity
