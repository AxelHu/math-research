module

public import FourClasses.Exterior

@[expose] public section

/-!
# An explicit classification of the represented binary phases

The group here is defined by the additive phase data alone. Perfect
realizability in one direction is supplied by Represents.optimal. A
converse from operator relations is separate.
-/

noncomputable section
namespace FourClasses

open FourGame

variable {G : Type*} [AddCommGroup G] {D : Diagonal G}

/-- The two questions of the second decomposition have unsigned pairings. -/
def Cancels (D : Diagonal G) (C : Fin 4 → Pairing G) : Prop :=
  ∀ x y : G × G, C 0 x.1 y.1 + C 1 x.2 y.2 =
    C 2 (D.u x) (D.u y) + C 3 (D.v x) (D.v y)

theorem cancel_iff [Finite G] {C : Fin 4 → Pairing G} (hc : ∀ i x, C i x x = 0) :
    Cancels D C ↔ Admissible D (C 0) ∧
      C = D.forms (C 0) ((C 0).comp D.M.toAddMonoidHom) := by
  choose B hb using (fun i => half_polarization (hc i))
  have he (i x y) := (hb i).1 x y
  have eq : Cancels D C ↔ (D.table B).Compatible := by
    simp only [Cancels,Table.Compatible,Diagonal.table,he]
  rw [eq]
  constructor
  · intro h
    have hp := recovered h
    have h0 : skewPart (B 0) = C 0 :=
      AddMonoidHom.ext fun x => AddMonoidHom.ext (he 0 x)
    rw [h0] at hp
    exact ⟨hp.admissible, funext fun i => AddMonoidHom.ext fun x =>
      AddMonoidHom.ext fun y => (he i x y).symm.trans (hp i x y)⟩
  · rintro ⟨_,heq⟩
    apply Polarizes.compatible (A := C 0)
    intro i x y
    rw [he,← heq]

theorem Local.zero (D : Diagonal G) : Local D 0 :=
  ⟨0,fun x => by simp⟩

theorem Represents.zero (D : Diagonal G) : Represents D 0 0 := by
  refine ⟨0,0,?_,?_,by simpa using Local.zero D⟩
  · intro i x y
    fin_cases i <;> simp [Diagonal.forms,Diagonal.rightForm,pull_apply,alt]
  · intro x y
    simp [Table.total_four,Diagonal.table]

def binaryPhases (D : Diagonal G) : AddSubgroup (G × G → Angle) where
  carrier := {s | (∀ x, s x + s x = 0) ∧ ∃ A, Represents D A s}
  zero_mem' := ⟨fun _ => zero_add _,0,Represents.zero D⟩
  add_mem' := by
    rintro s t ⟨hs,A,ha⟩ ⟨ht,B,hb⟩
    exact ⟨fun x => by rw [Pi.add_apply, add_add_add_comm,hs,ht,zero_add],A+B,ha.add hb⟩
  neg_mem' := by
    rintro s ⟨hs,A,ha⟩
    exact ⟨fun x => by rw [Pi.neg_apply,← neg_add,hs,neg_zero],-A,
      by simpa using (Represents.zero D).sub ha⟩

namespace Square

def representative (s : binaryPhases D) : admissibleGroup D :=
  ⟨s.property.2.choose, s.property.2.choose_spec.admissible⟩

theorem representative_spec (s : binaryPhases D) : Represents D (representative s).val s.val :=
  s.property.2.choose_spec

variable [Finite G]

theorem representative_eq (s : binaryPhases D) {A : admissibleGroup D}
    (h : Represents D A.val s.val) :
    obstruction D (representative s) = obstruction D A :=
  (class_equal_iff (representative_spec s) h).mpr (by rw [sub_self]; exact Local.zero D)

def classify (D : Diagonal G) : binaryPhases D →+ ((antisym D).ker →+ Angle) :=
  AddMonoidHom.mk' (fun s => obstruction D (representative s)) (by
    intro s t
    rw [← map_add]
    exact representative_eq (s+t) ((representative_spec s).add (representative_spec t)))

theorem classify_surjective (D : Diagonal G) : Function.Surjective (classify D) := by
  intro χ
  obtain ⟨A,rfl⟩ := obstruction_surjective D χ
  obtain ⟨s,hs,hz⟩ := Admissible.sign A.property
  exact ⟨⟨s,hz,A.val,hs⟩,representative_eq _ hs⟩

theorem classify_local_iff (s t : binaryPhases D) :
    classify D s = classify D t ↔ Local D (s.val - t.val) :=
  class_equal_iff (representative_spec s) (representative_spec t)

theorem classify_zero_iff (s : binaryPhases D) :
    classify D s = 0 ↔ Local D s.val :=
  (obstruction_zero_iff (representative s)).trans (representative_spec s).local_iff.symm

def correspondence (D : Diagonal G) :
    (binaryPhases D ⧸ (classify D).ker) ≃+ (admissibleGroup D ⧸ (obstruction D).ker) :=
  (QuotientAddGroup.quotientKerEquivOfSurjective _ (classify_surjective D)).trans
    (duality D).symm

end Square
end FourClasses
end
