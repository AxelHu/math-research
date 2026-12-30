module

public import PriceSpectrum.Common

/-! A common set of roots for all representatives of one weight vector. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Spectrum

open Finset
open scoped Fin.NatCast

variable {a p d s : ℕ} [NeZero a]
variable {C : Type*} [Fintype C] [DecidableEq C] {r : ℕ}
variable {X Y B : Paint C a} {c d' : C} {i : Fin a}

theorem common (hp : 1 < p) (r : ℕ) (A : Paint C a) (ha : 0 < len A) :
    ∃ S : Paint C a, r < len S ∧
      ∀ X, Covers p X A → Long p r C a (len X) →
        ∃ Y, Moves p r X Y ∧ Covers p Y S := by
  rcases lt_or_ge r (len A) with h | h
  · exact ⟨A,h,fun X hx _ => ⟨X,.refl _,hx⟩⟩
  obtain ⟨A',hn,he⟩ := expand hp ha r
  obtain ⟨S,hs,hh⟩ := common hp r A' (by omega)
  refine ⟨S,hs,fun X hx hl => ?_⟩
  obtain ⟨Y,hm,hy⟩ := he X hx (hl (len A) ha h (hx.residue hp))
  obtain ⟨Z,hz,hz'⟩ := hh Y hy (by rwa [hm.length])
  exact ⟨Z,hm.trans hz,hz'⟩
termination_by r + 1 - len A
decreasing_by omega

omit [DecidableEq C] [NeZero a] in
theorem peel_paint (h : 0 < len B) : ∃ c i, 0 < B c i := by
  by_contra! hn
  have : B = 0 := funext fun c => funext fun i => Nat.eq_zero_of_le_zero (hn c i)
  simp [this] at h

omit [NeZero a] in
theorem take_mark (h : 0 < len B) : ∃ c i T, B = T + dye c (mark i 1) := by
  obtain ⟨c,i,hc⟩ := peel_paint h
  obtain ⟨W,hw⟩ := peel hc
  obtain ⟨T,ht,_⟩ := remove_color hw
  exact ⟨c,i,T,ht⟩

omit [DecidableEq C] [NeZero a] in
theorem slots (h : r < len B) :
    ∃ S : Fin (r+1) → Paint C a, B = ∑ i, S i ∧ ∀ i, 0 < len (S i) := by
  classical
  induction r generalizing B with
  | zero => exact ⟨fun _ => B,by simp,fun _ => h⟩
  | succ r ih =>
    obtain ⟨c,i,T,rfl⟩ := take_mark (lt_of_le_of_lt (Nat.zero_le _) h)
    rw [len_add,len_dye,size_mark] at h
    obtain ⟨S,ht,hS⟩ := ih (B:=T) (by omega)
    refine ⟨Fin.cons (dye c (mark i 1)) S,?_,?_⟩
    · rw [Fin.sum_univ_succ]
      simp [ht,add_comm]
    · intro j
      refine Fin.cases ?_ (fun k => ?_) j
      · simp
      · simpa using hS k

theorem common_slots (hp : 1 < p) (r : ℕ) (A : Paint C a) (ha : 0 < len A) :
    ∃ S : Fin (r+1) → Paint C a, (∀ j, 0 < len (S j)) ∧
      ∀ X, Covers p X A → Long p r C a (len X) →
        ∃ Y, Moves p r X Y ∧ Covers p Y (∑ j, S j) := by
  obtain ⟨T,ht,hw⟩ := common hp r A ha
  obtain ⟨S,rfl,hs⟩ := slots ht
  exact ⟨S,hs,hw⟩

end PhasePrices.Spectrum
