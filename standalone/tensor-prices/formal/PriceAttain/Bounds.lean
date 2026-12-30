module

public import PriceAttain.Main
public import PriceSpectrum.Common

/-! Endpoints and the numerical bridge to the common-slot upper bound. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Attain

open PhasePrices.Polar PhasePrices.Witt.Path Finset
open scoped Classical

variable {K : Type*} [Field K] {X : Type*} [Fintype X] {m d n r p a : ℕ}

open PhasePrices.Spectrum
open scoped Fin.NatCast

variable [NeZero a]

theorem upper_single (p a : ℕ) [NeZero a] : upper p a 1 = 1 := by
  have hr (t : ℕ) (ht : 0 < t) (ha : t ≤ a) : rise a 1 t = 1 := by
    apply le_antisymm
    · rw [rise_le]; simpa
    by_contra! h
    have he : rise a 1 t = 0 := by omega
    have hs := rise_spec a 1 t
    rw [he,zero_mul,mul_one] at hs
    omega
  rw [upper, weighed, sum_eq_single 0]
  · simp [evenMarks,hr 1 (by decide) (NeZero.pos a)]
  · intro i hi hi0
    have hi' := mem_range.mp hi
    rw [evenMarks,Fin.val_natCast,Nat.mod_eq_of_lt hi',hr _ (by omega) hi',
      hr _ (by omega) hi'.le, Nat.sub_self, mul_zero]
  simp [NeZero.pos a]

theorem upper_mod (hp : 1 < p) : upper p a d ≡ d [MOD p-1] := by
  have he : p ≡ 1 [MOD p-1] := ((Nat.modEq_iff_dvd' hp.le).mpr (dvd_refl _)).symm
  have hh (s : Finset ℕ) : (∑ i ∈ s, p^i * evenMarks a d i) ≡
      (∑ i ∈ s, evenMarks a d i) [MOD p-1] := by
    induction s using Finset.induction_on with
    | empty => simp [Nat.ModEq]
    | insert i s hi ih =>
      rw [sum_insert hi,sum_insert hi]
      apply Nat.ModEq.add _ ih
      simpa using (he.pow i).mul_right (evenMarks a d i)
  have h := hh (range a)
  change upper p a d ≡ pref (evenMarks a d) a [MOD p-1] at h
  simpa using h

theorem possible_top (hp : 1 < p) (hr : 2 ≤ r) (hm : 0 < m) :
    Possible p a m r (if m = 1 then upper p a r else max (upper p a r) (r+p^a-1)) := by
  have hl : r ≤ upper p a r := (strict_upper hp.le a).id_le _
  have hu : Possible p a m r (upper p a r) :=
    ⟨hl,r,hr,le_rfl,upper_mod hp,Or.inl le_rfl⟩
  split
  · exact hu
  rename_i h
  rcases le_total (r+p^a-1) (upper p a r) with ht|ht
  · rw [max_eq_left ht]
    exact hu
  rw [max_eq_right ht]
  refine ⟨hl.trans ht,r,hr,le_rfl,?_,Or.inr ⟨by omega,le_rfl⟩⟩
  apply Nat.ModEq.symm
  rw [Nat.modEq_iff_dvd' (hl.trans ht),show r+p^a-1-r = p^a-1 by omega]
  exact turn_residue hp a

/-- A missing degree passes the common-slot test. If two colors were
available but n < r+q, then n-(q-1) itself would be an admissible d. -/
theorem long_of_missing (hp : 1 < p) (hr : 2 ≤ r) (hn : r ≤ n)
    (h : ¬ Possible p a m r n) : Long p r (Fin m) a n := by
  intro d hd hdr he
  constructor
  · by_cases hd2 : 2 ≤ d
    · by_contra! ht
      exact h ⟨hn,d,hd2,hdr,he.symm,Or.inl ht⟩
    rw [show d = 1 by omega,upper_single]
    omega
  intro hd2 i j hij
  have hm : 2 ≤ m := by
    have hij' : i.val ≠ j.val := fun e => hij (Fin.ext e)
    omega
  by_contra! hlt
  have hc : d+p^a-1 < n := by
    by_contra! ht
    exact h ⟨hn,d,hd2,hdr,he.symm,Or.inr ⟨hm,ht⟩⟩
  let t := n-(p^a-1)
  have hv : p^a > 0 := pow_pos hp.pos _
  apply h
  refine ⟨hn,t,by dsimp [t]; omega,by dsimp [t]; omega,?_,Or.inr ⟨hm,by dsimp [t]; omega⟩⟩
  apply Nat.ModEq.symm
  rw [Nat.modEq_iff_dvd' (show t ≤ n from Nat.sub_le _ _),show n-t = p^a-1 by dsimp [t]; omega]
  exact turn_residue hp a

theorem possible_not_long (h : Possible p a m r n) : ¬ Long p r (Fin m) a n := by
  obtain ⟨hn,d,hd,hdr,he,h⟩ := h
  intro ht
  obtain ⟨h1,h2⟩ := ht d (by omega) hdr he.symm
  rcases h with h|⟨hm,h⟩
  · omega
  have h3 := h2 hd (⟨0,by omega⟩ : Fin m) (⟨1,hm⟩ : Fin m) (by simp)
  omega

end PhasePrices.Attain
