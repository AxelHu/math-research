module

public import PriceSpectrum.Paint

/-! Trading two groups of factors that have the same cyclic weight. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Spectrum

open Finset
open scoped Fin.NatCast

variable {a p d s : ℕ} [NeZero a]
variable {C : Type*} [Fintype C] [DecidableEq C] {r : ℕ}
variable {X Y B : Paint C a} {c d' : C} {i : Fin a}

/-- Exchange colors on two blocks representing the same one-letter weight.
The spare entries ensure the comparison itself has at least r+1 slots. -/
inductive Moves (p r : ℕ) : Paint C a → Paint C a → Prop where
  | refl (X : Paint C a) : Moves p r X X
  | step (T : Paint C a) (c d : C) (i : Fin a) (D : Marks a)
      (hd : Above p D (mark i 1)) (ht : r+1 ≤ len T + 2)
      {Y : Paint C a} (tail : Moves p r (T + dye c D + dye d (mark i 1)) Y) :
      Moves p r (T + dye c (mark i 1) + dye d D) Y

theorem Moves.trans {Z : Paint C a} (h : Moves p r X Y) (g : Moves p r Y Z) :
    Moves p r X Z := by
  induction h with
  | refl => exact g
  | step _ _ _ _ _ hd ht _ ih => exact .step _ _ _ _ _ hd ht (ih g)

theorem Moves.length (h : Moves p r X Y) : len Y = len X := by
  induction h with
  | refl => rfl
  | step _ _ _ _ _ _ _ _ ih =>
    simp only [ih,len_add,len_dye]
    omega

theorem trade (hp : 1 < p) (h : Covers p X B)
    (he : value p (X c) i = value p (B c) i)
    (hg : value p (B d') i < value p (X d') i)
    (budget : r+p^a ≤ len X)
    {U : Marks a} (hu : B c = U + mark i 1) :
    ∃ Y, Moves p r X Y ∧ Above p (Y c) (U + mark (i-1) p) ∧
      ∀ j, j ≠ c → Above p (Y j) (B j) := by
  have hcd : c ≠ d' := by rintro rfl; omega
  obtain ⟨W,hw,hw'⟩ := (h c).singleton hp he hu
  obtain ⟨F,D,hd,hf,hD,hv⟩ := (h d').branch hp hg
  obtain ⟨X',hx,hx'⟩ := remove_color hd
  rw [hx,Pi.add_apply,dye_other hcd,add_zero] at hw
  obtain ⟨T,ht,ht'⟩ := remove_color hw
  rw [ht,Pi.add_apply,dye_other hcd.symm,add_zero] at hx'
  rw [ht] at hx
  have count : r+1 ≤ len T + 2 := by
    have hs := value_ge hp.le D i
    rw [hx] at budget
    simp only [len_add,len_dye,size_mark] at budget
    omega
  have step := Moves.step T c d' i D (hD.trans (above_split hp i)) count (.refl _)
  rw [← hx] at step
  refine ⟨_,step,?_,?_⟩
  · simpa [hcd,ht'] using hw' D hD
  · intro j hj
    by_cases h' : j = d'
    · subst j
      simpa [hcd.symm,hx'] using hf
    · simpa [hx,hj,h'] using h j

end PhasePrices.Spectrum
