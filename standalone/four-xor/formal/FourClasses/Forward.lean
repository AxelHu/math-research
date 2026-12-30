module

public import FourClasses.Equivalence
public import FourClasses.Columns

@[expose] public section

/-! # The forward map, binary representatives and compressed strategies -/

noncomputable section
namespace FourClasses

open FourGame

variable {G : Type*} [AddCommGroup G] {D : Diagonal G} {A : Pairing G}
variable {s : G × G → Angle}

theorem Admissible.forms_alternating (ha : Admissible D A) (i : Fin 4) (x : G) :
    D.forms A (A.comp D.M.toAddMonoidHom) i x x = 0 := by
  fin_cases i
  · exact ha.1 x
  · exact ha.2 x
  · exact (congrArg₂ (· + ·) (ha.1 x) (ha.2 x)).trans (zero_add 0)
  · exact (congrArg₂ (· + ·) (ha.1 (D.M x)) (ha.2 x)).trans (zero_add 0)

theorem forms_equiv (ha : Admissible D A) (i : Fin 4) :
    ∃ e : G ≃+ G, ∀ x, D.forms A (A.comp D.M.toAddMonoidHom) i x = A (e x) := by
  let e : Fin 4 → (G ≃+ G) := ![AddEquiv.refl G,D.M,D.U,D.U.trans D.M]
  refine ⟨e i,fun x => AddMonoidHom.ext fun y => ?_⟩
  rw [forms_value ha]
  fin_cases i <;> rfl

variable [Finite G]

theorem Admissible.forms_size (ha : Admissible D A) (i : Fin 4) :
    size (D.forms A (A.comp D.M.toAddMonoidHom) i) = size A := by
  obtain ⟨e,he⟩ := forms_equiv ha i
  apply le_antisymm
  · apply size_le e
    intro x y h
    rw [he, he, h]
  · apply size_le e.symm
    intro x y h
    rwa [he, he, e.apply_symm_apply, e.apply_symm_apply] at h

theorem Admissible.polarizations (ha : Admissible D A) :
    ∃ B, Polarizes D A B ∧ ∀ i, size (B i) ^ 2 = size A := by
  choose B hB using (fun i => half_polarization (ha.forms_alternating i))
  exact ⟨B, fun i => (hB i).1,fun i => (hB i).2.trans (ha.forms_size i)⟩

omit [Finite G] in
theorem of_refinement {B : Fin 4 → Pairing G} {q : G × G → Angle}
    (hb : Polarizes D A B) (hq : Refines (D.table B).total q) :
    Represents D A q := by
  exact ⟨B,q,hb,hq,0,fun x => by simp⟩

theorem Admissible.sign (ha : Admissible D A) :
    ∃ s, Represents D A s ∧ ∀ x, s x + s x = 0 := by
  obtain ⟨B,hb,_⟩ := ha.polarizations
  obtain ⟨P⟩ := (D.table B).has_phases hb.compatible
  refine ⟨P.target,⟨B,P.q,hb,P.law,P.a,fun x => ?_⟩,P.order⟩
  simp only [Pi.sub_apply, Table.Phases.target, Table.corrected, Fin.sum_univ_four,
    add_sub_cancel_left]
  rfl

theorem Represents.phase_choice (hs : Represents D A s) (hz : ∀ x, s x + s x = 0)
    {B : Fin 4 → Pairing G} (hb : Polarizes D A B) :
    ∃ P : (D.table B).Phases, P.target = s := by
  obtain ⟨q,hq⟩ := (D.table B).has_refinement hb.compatible
  obtain ⟨f,hf⟩ := hs.same_class (of_refinement hb hq)
  have he (x) : (D.table B).corrected q f x = s x := by
    rw [Table.corrected, ← local_expansion B hf]
    exact add_sub_cancel _ _
  exact ⟨⟨q,f,hq,fun x => by rw [he]; exact hz x⟩,funext he⟩

omit [Finite G] in
theorem Represents.perfect [Fintype G] (hs : Represents D A s)
    (hz : ∀ x, s x + s x = 0) :
    PerfectFor (Bool × Fin (size A).sqrt) D.questions (fun x => cis (s x)) := by
  obtain ⟨B,hb,hc⟩ := hs.admissible.polarizations
  obtain ⟨P,he⟩ := hs.phase_choice hz hb
  have hsize (i) : size ((D.table B).form i) = (size A).sqrt := by
    change size (B i) = _
    rw [← hc i, sq, Nat.sqrt_eq]
  rw [← he]
  exact (columns hsize).perfect P hb.compatible

end FourClasses
end
