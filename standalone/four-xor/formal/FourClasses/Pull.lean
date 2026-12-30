module

public import FourClasses.Minimum

@[expose] public section

/-!
# Functoriality in the question module

Pullback through an intertwiner does not increase either minimum.
A section gives equality. On classes these pullbacks add in the map.
-/

noncomputable section
namespace FourClasses

open FourGame

variable {G X : Type*} [AddCommGroup G] [AddCommGroup X]
variable {D : Diagonal G} {E : Diagonal X} {A : Pairing G} {f g : X →+ G}

def Intertwines (E : Diagonal X) (D : Diagonal G) (f : X →+ G) : Prop :=
  ∀ x, f (E.M x) = D.M (f x)

def both (f : X →+ G) : X × X →+ G × G :=
  (f.comp (AddMonoidHom.fst _ _)).prod (f.comp (AddMonoidHom.snd _ _))

theorem Intertwines.add (hf : Intertwines E D f) (hg : Intertwines E D g) :
    Intertwines E D (f+g) := by
  intro x
  rw [AddMonoidHom.add_apply, AddMonoidHom.add_apply, hf, hg, map_add]

theorem Intertwines.v (hf : Intertwines E D f) (x : X × X) :
    D.v (both f x) = f (E.v x) := by
  apply D.U.injective
  rw [D.apply_v, D.hU, ← hf, ← map_add, ← E.hU, E.apply_v, map_sub]
  rfl

theorem Intertwines.u (hf : Intertwines E D f) (x : X × X) :
    D.u (both f x) = f (E.u x) := by
  change f x.2 - D.v (both f x) = f (x.2 - E.v x)
  rw [hf.v, map_sub]

theorem Intertwines.admissible (hf : Intertwines E D f) (ha : Admissible D A) :
    Admissible E (pull A f) := by
  refine ⟨fun x => ha.1 (f x),fun x => ?_⟩
  rw [pull_apply, hf, ha.2]

theorem Intertwines.kernel (hf : Intertwines E D f) (ha : Kernel D A) :
    Kernel E (pull A f) := by
  obtain ⟨P,hp,hb⟩ := ha
  refine ⟨pull P f, fun x y => hp (f x) (f y),fun x y => ?_⟩
  rw [pull_apply, pull_apply, hf, hf, hb]

theorem Intertwines.least_le [Finite G] (hf : Intertwines E D f) (A : Pairing G) :
    least E (pull A f) ≤ least D A := by
  obtain ⟨B,hb,he⟩ := least_spec D A
  have hk : Kernel E (pull A f - pull B f) := hf.kernel hb
  rw [← he]
  exact (FourClasses.least_le hk).trans (size_pull_le B f)

theorem Intertwines.rho_le [Finite G] (hf : Intertwines E D f) (ha : Admissible D A) :
    rho E (pull A f) ≤ rho D A := by
  obtain ⟨P,hp,he⟩ := rho_spec ha
  have hp' (x y : X) : alt (pull P f) x y = pull A f x y := hp (f x) (f y)
  have h : defect E (pull P f) = pull (defect D P) f := by
    ext x y
    rw [defect_apply, pull_apply, pull_apply, hf, hf, pull_apply, defect_apply]
  rw [← he]
  refine (FourClasses.rho_le E hp').trans ?_
  rw [h]
  exact size_pull_le _ _

theorem Intertwines.rank_eq [Finite G] [Finite X] (hf : Intertwines E D f)
    {j : G →+ X} (hj : Intertwines D E j) (hs : Function.LeftInverse f j)
    (ha : Admissible D A) :
    rho E (pull A f) = rho D A ∧ least E (pull A f) = least D A := by
  have he : pull (pull A f) j = A := by
    ext x y
    rw [pull_apply, pull_apply, hs x, hs y]
  refine ⟨le_antisymm (hf.rho_le ha) ?_,le_antisymm (hf.least_le A) ?_⟩
  · simpa only [he] using hj.rho_le (hf.admissible ha)
  · simpa only [he] using hj.least_le (pull A f)

theorem Intertwines.polarizes (hf : Intertwines E D f) {B : Fin 4 → Pairing G}
    (hb : Polarizes D A B) : Polarizes E (pull A f) (fun i => pull (B i) f) := by
  intro i x y
  have hu (z) : f (E.U z) = D.U (f z) := by rw [E.hU, D.hU, map_add, hf]
  have he := hb i (f x) (f y)
  rw [forms_value hb.admissible] at he
  rw [forms_value (hf.admissible hb.admissible), pull_apply]
  change alt (B i) (f x) (f y) = _
  rw [he]
  fin_cases i <;> simp [hf _, hu]

theorem Intertwines.represents (hf : Intertwines E D f) {s : G × G → Angle}
    (hs : Represents D A s) : Represents E (pull A f) (s ∘ both f) := by
  obtain ⟨B,q,hb,hq,g,hg⟩ := hs
  refine ⟨_,q ∘ both f,hf.polarizes hb,?_,fun i => g i ∘ f,fun x => ?_⟩
  · intro x y
    simp only [Function.comp_apply, map_add, hq _ _, Table.total_four, Diagonal.table,
      pull_apply, hf.u,hf.v]
    rfl
  · have he := hg (both f x)
    rw [hf.u,hf.v] at he
    exact he

theorem Intertwines.cross_kernel (hf : Intertwines E D f) (hg : Intertwines E D g)
    (ha : Admissible D A) : Kernel E (pull A (f+g) - (pull A f + pull A g)) := by
  let P : Pairing X := ((A.comp f).flip.comp g).flip
  have hp (x y) : P x y = A (f x) (g y) := rfl
  refine ⟨P,fun x y => ?_,fun x y => ?_⟩
  · simp only [alt,hp,AddMonoidHom.sub_apply,AddMonoidHom.add_apply,pull_apply,map_add]
    rw [alternating_skew ha.1 (g x) (f y)]
    abel
  · rw [hp,hp,hf,hg,ha.balanced]

end FourClasses
end
