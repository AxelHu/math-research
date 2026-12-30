module

public import PriceSpectrum.Path

/-! An extra slot when at least r roots are already present. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Spectrum

open Finset
open scoped Fin.NatCast

variable {a p d s : ℕ} [NeZero a]
variable {C : Type*} [Fintype C] [DecidableEq C] {r : ℕ}
variable {X Y B : Paint C a} {c d' : C} {i : Fin a}


omit [DecidableEq C] in
theorem Covers.size_le (hp : 1 < p) (h : Covers p X B) : len B ≤ len X := by
  rw [len_eq,len_eq]
  exact sum_le_sum (fun c _ => mass_compare hp (h c).bound)

omit [Fintype C] [DecidableEq C] in
theorem Room.more {l n : ℕ} (h : Room p r C a d n) (hn : n ≤ l) :
    Room p r C a d l :=
  ⟨h.1.trans_le hn,fun hx c e hc => (h.2 hx c e hc).trans hn⟩

theorem last_slots (hp : 1 < p) (hr : 0 < r) (hb : r ≤ len B) :
    ∃ S : Fin (r+1) → Paint C a, (∀ j, 0 < len (S j)) ∧
      ∀ X, Covers p X B → (len B = r → Room p r C a r (len X)) →
        ∃ Y, Moves p r X Y ∧ Covers p Y (∑ j, S j) := by
  rcases hb.eq_or_lt with he|hl
  · obtain ⟨T,ht,h⟩ := expand hp (hr.trans_le hb) r
    obtain ⟨S,rfl,hs⟩ := slots (B:=T) (r:=r) (by omega)
    refine ⟨S,hs,fun X hx hh => h X hx ?_⟩
    rw [← he]
    exact hh he.symm
  · obtain ⟨S,rfl,hs⟩ := slots hl
    exact ⟨S,hs,fun X hx _ => ⟨X,.refl _,hx⟩⟩

end PhasePrices.Spectrum
