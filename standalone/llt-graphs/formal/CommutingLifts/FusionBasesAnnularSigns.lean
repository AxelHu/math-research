module
public import CommutingLifts.FusionBasesAnnularPower
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Logic.Equiv.Defs

/-!
# Both signs and the two possible ranks at a visible leaf
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace FusionBases

open Finset
open scoped Classical

namespace Annular

/-- A path to a remaining visible vertex fixes one of the intervals. -/
structure Paths (ι : Type*) where
  last : ι → ℤ
  wind : ι → ℤ
  len : ι → ℕ
  nearest : ∃ i, len i = 1
  positive : ∀ i, 0 < len i
  parity : ℤ
  aligned : ∀ i, (last i + wind i - len i - parity) % 2 = 0

namespace Paths

variable {ι : Type*} (P : Paths ι) (u : ℤ)

def center (i : ι) := P.last i + P.wind i * u

def legal (x : ℤ) : Prop :=
  (x - P.parity) % 2 = 0 ∧
  ∀ i, P.center u i - (P.len i : ℤ) ≤ x ∧ x ≤ P.center u i + P.len i

def shorten (k : ℤ) : Prop :=
  ∀ i j, P.center u i - P.center u j ≤ (P.len i : ℤ) + P.len j - 2*k

variable [Fintype ι]

def left : ℤ :=
  univ.sup' (by obtain ⟨i, _⟩ := P.nearest; exact ⟨i, mem_univ _⟩)
    (fun i => P.center u i - P.len i)

theorem le_left (i : ι) : P.center u i - P.len i ≤ P.left u :=
  le_sup' (fun j => P.center u j - P.len j) (mem_univ i)

theorem attains : ∃ i, P.left u = P.center u i - P.len i := by
  obtain ⟨i, hi⟩ := P.nearest
  obtain ⟨j, _, hj⟩ := exists_mem_eq_sup'
    (show (univ : Finset ι).Nonempty from ⟨i, mem_univ _⟩)
    (fun k => P.center u k - P.len k)
  exact ⟨j, hj⟩

theorem parity_left (hu : u = 1 ∨ u = -1) : (P.left u - P.parity) % 2 = 0 := by
  obtain ⟨i, hi⟩ := P.attains u
  rw [hi, center]
  have := P.aligned i
  rcases hu with rfl|rfl <;> simp only [mul_one, mul_neg] <;> omega

theorem rank_iff (hu : u = 1 ∨ u = -1) {k : ℤ} (hk : 0 ≤ k) :
    P.shorten u k ↔ P.legal u (P.left u + 2*k) := by
  constructor
  · intro h
    have pn := P.parity_left u hu
    refine ⟨by omega, fun i => ?_⟩
    obtain ⟨j, hj⟩ := P.attains u
    have lo := P.le_left u i
    have hi := h j i
    omega
  · rintro ⟨_, h⟩ i j
    have a := P.le_left u i
    have b := (h j).2
    omega

def idx (x : ℤ) := (x - P.left u)/2

theorem restore (hu : u = 1 ∨ u = -1) {x : ℤ} (hx : P.legal u x) :
    P.left u + 2 * P.idx u x = x ∧ 0 ≤ P.idx u x ∧ P.idx u x ≤ 1 := by
  obtain ⟨i, hi⟩ := P.attains u
  obtain ⟨j, hj⟩ := P.nearest
  have a := P.parity_left u hu
  have b := hx.1
  have c := hx.2 i
  have d := hx.2 j
  have e := P.le_left u j
  unfold idx
  omega

def ranks (hu : u = 1 ∨ u = -1) :
    {x : ℤ // P.legal u x} ≃ {k : ℤ // 0 ≤ k ∧ k ≤ 1 ∧ P.shorten u k} where
  toFun := fun x =>
    let h := P.restore u hu x.property
    ⟨P.idx u x, h.2.1, h.2.2, (P.rank_iff u hu h.2.1).mpr (h.1.symm ▸ x.property)⟩
  invFun := fun k => ⟨P.left u + 2*k.val, (P.rank_iff u hu k.property.1).mp k.property.2.2⟩
  left_inv := fun x => Subtype.ext (P.restore u hu x.property).1
  right_inv := by
    intro k
    apply Subtype.ext
    change P.idx u (P.left u + 2*k.val) = k.val
    unfold idx
    omega

end Paths
end Annular

end FusionBases

end
end CommutingLifts
