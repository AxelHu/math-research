module

public import FourClasses.Sum

@[expose] public section

/-!
# Repeated games with one output per player

The index type is arbitrary and finite. The equality of minima requires
at least one coordinate. No uniformity of the questions enters this part.
-/

noncomputable section
namespace FourClasses

open FourGame

variable {G : Type*} [AddCommGroup G] {D : Diagonal G}
variable {A : Pairing G} {s : G × G → Angle}

variable (ι : Type*) [Fintype ι]

def pointwise (e : G ≃+ G) : (ι → G) ≃+ (ι → G) where
  toFun x i := e (x i)
  invFun x i := e.symm (x i)
  left_inv := fun x => funext fun i => e.symm_apply_apply (x i)
  right_inv := fun x => funext fun i => e.apply_symm_apply (x i)
  map_add' := fun x y => funext fun i => map_add e (x i) (y i)

def copies (D : Diagonal G) : Diagonal (ι → G) :=
  ⟨pointwise ι D.M,pointwise ι D.U,fun x => funext fun i => D.hU (x i)⟩

def slot (i : ι) : (ι → G) →+ G :=
  AddMonoidHom.mk' (fun x => x i) (fun _ _ => rfl)

def foldMap : (ι → G) →+ G := ∑ i : ι, slot ι i

def orthogonal (A : Pairing G) : Pairing (ι → G) := ∑ i : ι, pull A (slot ι i)

def repeated (s : G × G → Angle) (z : (ι → G) × (ι → G)) : Angle :=
  ∑ i, s (z.1 i,z.2 i)

omit [Fintype ι] in
theorem slot_intertwines (D : Diagonal G) (i : ι) :
    Intertwines (copies ι D) D (slot ι i) := fun _ => rfl

theorem fold_intertwines (D : Diagonal G) : Intertwines (copies ι D) D (foldMap ι) :=
  Intertwines.sum (slot_intertwines ι D) _

theorem repeated_rep (hs : Represents D A s) :
    Represents (copies ι D) (orthogonal ι A) (repeated ι s) := by
  have h := Represents.sum (fun i => (slot_intertwines ι D i).represents hs) Finset.univ
  have he : (∑ i, s ∘ both (slot ι i)) = repeated ι s := by
    funext x
    rw [Finset.sum_apply]
    rfl
  rw [he] at h
  exact h

theorem fold_kernel (ha : Admissible D A) :
    Kernel (copies ι D) (pull A (foldMap ι) - orthogonal ι A) :=
  pull_sum_kernel ha (slot_intertwines ι D) _

theorem fold_section [Nonempty ι] (D : Diagonal G) :
    ∃ j : G →+ (ι → G), Intertwines D (copies ι D) j ∧ Function.LeftInverse (foldMap ι) j := by
  classical
  obtain ⟨i⟩ := ‹Nonempty ι›
  let j : G →+ (ι → G) := AddMonoidHom.mk'
    (fun x t => if t = i then x else 0) (by
      intro x y
      funext t
      simp only [Pi.add_apply]
      split <;> simp)
  refine ⟨j,fun x => ?_,fun x => ?_⟩
  · funext t
    change (if t = i then D.M x else 0) = D.M (if t = i then x else 0)
    split <;> simp
  · rw [foldMap,AddMonoidHom.finsetSum_apply]
    change (∑ t, if t = i then x else 0) = x
    simp

variable [Finite G]

theorem repeated_fold (hs : Represents D A s) :
    Represents (copies ι D) (pull A (foldMap ι)) (repeated ι s) :=
  (repeated_rep ι hs).change (fold_kernel ι hs.admissible).reverse

theorem repeated_local (hs : Represents D A s) :
    Local (copies ι D) (repeated ι s - s ∘ both (foldMap ι)) :=
  (repeated_fold ι hs).same_class ((fold_intertwines ι D).represents hs)

theorem repeated_ranks [Nonempty ι] (ha : Admissible D A) :
    rho (copies ι D) (orthogonal ι A) = rho D A ∧
    least (copies ι D) (orthogonal ι A) = least D A := by
  obtain ⟨j,hj,hs⟩ := fold_section ι D
  have hf := fold_intertwines ι D
  rw [← rho_congr (hf.admissible ha) (fold_kernel ι ha), ← least_congr (fold_kernel ι ha)]
  exact hf.rank_eq hj hs ha

omit [Finite G] in
theorem repeated_perfect [Fintype G] [Nonempty ι] (hs : Represents D A s)
    (hz : ∀ x, s x + s x = 0) :
    PerfectFor (Bool × Fin (least D A).sqrt) (copies ι D).questions
      (fun x => cis (repeated ι s x)) := by
  classical
  rw [← (repeated_ranks ι hs.admissible).2]
  apply (repeated_rep ι hs).optimal
  intro x
  simp only [repeated, ← Finset.sum_add_distrib, hz, Finset.sum_const_zero]

end FourClasses
end
