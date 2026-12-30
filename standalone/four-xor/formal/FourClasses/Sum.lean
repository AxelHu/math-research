module

public import FourClasses.Pull

@[expose] public section

/-! # Additivity of pullbacks modulo balanced skew parts -/

noncomputable section
namespace FourClasses

open FourGame

variable {G X ι : Type*} [AddCommGroup G] [AddCommGroup X]
variable {D : Diagonal G} {E : Diagonal X} {A A' : Pairing G}

theorem Kernel.add (ha : Kernel D A) (hb : Kernel D A') : Kernel D (A+A') := by
  simpa using ha.sub ((Kernel.zero D).sub hb)

theorem Kernel.sum {C : ι → Pairing G} (hc : ∀ i, Kernel D (C i)) (s : Finset ι) :
    Kernel D (∑ i ∈ s, C i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Kernel.zero D
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hc a).add ih

variable {f : ι → X →+ G}

theorem Intertwines.sum (hf : ∀ i, Intertwines E D (f i)) (s : Finset ι) :
    Intertwines E D (∑ i ∈ s, f i) := by
  intro x
  simp only [AddMonoidHom.finsetSum_apply, map_sum, fun i => hf i x]

theorem pull_sum_kernel (ha : Admissible D A) (hf : ∀ i, Intertwines E D (f i))
    (s : Finset ι) :
    Kernel E (pull A (∑ i ∈ s, f i) - ∑ i ∈ s, pull A (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,Finset.sum_empty,sub_zero]
    have he : pull A (0 : X →+ G) = 0 := by ext x y; simp [pull_apply]
    rw [he]
    exact Kernel.zero E
  | @insert a s ha' ih =>
    rw [Finset.sum_insert ha',Finset.sum_insert ha']
    have h := ((hf a).cross_kernel (Intertwines.sum hf s) ha).add ih
    convert h using 1
    abel

theorem Represents.sum {C : ι → Pairing G} {q : ι → G × G → Angle}
    (h : ∀ i, Represents D (C i) (q i)) (s : Finset ι) :
    Represents D (∑ i ∈ s, C i) (∑ i ∈ s, q i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    refine ⟨0,0,?_,?_,0,fun x => by simp⟩
    · intro i x y
      fin_cases i <;> simp [Diagonal.forms, Diagonal.rightForm, pull_apply, alt]
    · intro x y
      simp [Table.total_four,Diagonal.table]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha,Finset.sum_insert ha]
    exact (h a).add ih

end FourClasses
end
