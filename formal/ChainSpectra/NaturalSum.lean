import ChainSpectra.Kernel

/-! The recursive definition of the Hessenberg natural sum.
Each move strictly decreases exactly one of the two coordinates. -/

noncomputable section
open Set Order
namespace ChainSpectra

universe u

def nsum (a b : Ordinal.{u}) : Ordinal.{u} :=
  max (⨆ i : Iio a, succ (nsum i.val b))
      (⨆ j : Iio b, succ (nsum a j.val))
termination_by (a,b)
decreasing_by
  · exact Prod.Lex.left _ _ i.property
  · exact Prod.Lex.right _ j.property

variable {a b c : Ordinal.{u}}

theorem lt_nsum :
    c < nsum a b ↔ (∃ i < a, c ≤ nsum i b) ∨ (∃ j < b, c ≤ nsum a j) := by
  rw [nsum, lt_max_iff,Ordinal.lt_iSup_iff,Ordinal.lt_iSup_iff]
  simp only [lt_succ_iff, Subtype.exists, mem_Iio, exists_prop]

theorem nsum_strict_left (b : Ordinal.{u}) : StrictMono (fun a => nsum a b) :=
  fun a _ h => lt_nsum.mpr (.inl ⟨a,h,le_rfl⟩)

theorem nsum_strict_right (a : Ordinal.{u}) : StrictMono (nsum a) :=
  fun b _ h => lt_nsum.mpr (.inr ⟨b,h,le_rfl⟩)

theorem nsum_mono {x y : Ordinal.{u}} (ha : x ≤ a) (hb : y ≤ b) :
    nsum x y ≤ nsum a b :=
  ((nsum_strict_left _).monotone ha).trans ((nsum_strict_right _).monotone hb)

theorem left_le_nsum (a b : Ordinal.{u}) : a ≤ nsum a b := by
  induction a using Ordinal.lt_wf.induction with
  | h a ih =>
    by_contra! h
    have hlt := lt_nsum (a := a) (b := b) (c := nsum a b)
    exact (lt_irrefl _ (hlt.mpr (.inl ⟨_,h,ih _ h⟩)))

theorem right_le_nsum (a b : Ordinal.{u}) : b ≤ nsum a b := by
  induction b using Ordinal.lt_wf.induction with
  | h b ih =>
    by_contra! h
    have hlt := lt_nsum (a := a) (b := b) (c := nsum a b)
    exact (lt_irrefl _ (hlt.mpr (.inr ⟨_,h,ih _ h⟩)))

end ChainSpectra
