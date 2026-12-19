import MultiplicativeConvolutions.ExchangeShiftGeometry
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.ModEq

/-! Finite odd-denominator shifts provide a common nested dyadic origin.
Doubling permutes residues; at any refinement level the shift still has
the same uniform law. The boundary enclosure uses the actual point,
not a possibly shift-dependent representative. -/
noncomputable section
namespace MultiplicativeConvolutions.DyadicShiftPermutation
open Set Finset
open MultiplicativeConvolutions.ExchangeShiftGeometry
open scoped Classical BigOperators

def doubleShift (q : ℕ) (hq : Odd q) : Equiv.Perm (Fin q) := by
  have hq₀ : 0<q := Nat.pos_of_ne_zero (by intro h; simp [h] at hq)
  let f (i : Fin q) : Fin q := ⟨(2*i.val)%q,Nat.mod_lt _ hq₀⟩
  have hf : Function.Injective f := by
    intro i k h
    have hM : 2*i.val ≡ 2*k.val [MOD q] := congrArg Fin.val h
    have hE := Nat.ModEq.cancel_left_of_coprime hq.coprime_two_right hM
    apply Fin.ext
    simpa only [Nat.ModEq,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt k.isLt] using hE
  exact Equiv.ofBijective f hf.bijective_of_finite

theorem doubleShift_val (q : ℕ) (hq : Odd q) (i : Fin q) :
    (doubleShift q hq i).val=(2*i.val)%q := rfl

theorem doubling_floor (q : ℕ) (hq : Odd q) (i : Fin q) (x : ℝ) :
    ⌊2*x+((doubleShift q hq i).val:ℝ)/q⌋+(2*i.val/q : ℕ)=⌊2*(x+(i.val:ℝ)/q)⌋ := by
  have hq₀ : q≠0 := by intro h; simp [h] at hq
  have hq' : (q:ℝ)≠0 := by exact_mod_cast hq₀
  have hN := Nat.mod_add_div (2*i.val) q
  have hR : (((2*i.val)%q:ℕ):ℝ)+(q:ℝ)*((2*i.val/q:ℕ):ℝ)=2*(i.val:ℝ) := by exact_mod_cast hN
  rw [doubleShift_val,←Int.floor_add_natCast]
  congr 1
  field_simp
  linarith

theorem two_child_options (u : ℝ) : ⌊2*u⌋=2*⌊u⌋ ∨ ⌊2*u⌋=2*⌊u⌋+1 := by
  have h₁ := Int.floor_le u
  have h₂ := Int.lt_floor_add_one u
  have h₃ := Int.floor_le (2*u)
  have h₄ := Int.lt_floor_add_one (2*u)
  have hlo : (2*⌊u⌋:ℤ)≤⌊2*u⌋ := Int.le_floor.mpr (by push_cast; linarith)
  have hhi : ⌊2*u⌋<(2*⌊u⌋+2:ℤ) := Int.floor_lt.mpr (by push_cast; linarith)
  omega

variable {J : Type*} [Fintype J]
theorem bad_boundary_shifts (q : ℕ) (hq : 0<q) (x : J→ℝ) (ε : ℝ) (hε : 0≤ε) (hsmall : 2*ε<1/(q:ℝ)) :
    (Finset.univ.filter (fun i : Fin q=>shiftLabel q i (fun j=>x j-ε)≠shiftLabel q i (fun j=>x j+ε))).card≤Fintype.card J := by
  apply bad_diagonal_shift_card q hq
  intro j
  rw [show (x j-ε)-(x j+ε)=-(2*ε) by ring,abs_neg,abs_of_nonneg (by positivity)]
  exact hsmall

end MultiplicativeConvolutions.DyadicShiftPermutation
