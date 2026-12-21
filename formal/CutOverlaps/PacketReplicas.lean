import CutOverlaps.PacketBudget

/-! A product of r repetitions of an entire array of old variables,
with the same law on every group. The coordinate widths may vary. -/

noncomputable section
open Finset
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.Packet

open MeasureTheory
variable {E : Type*} {m : ℕ}

def pairIndex (r m : ℕ) : Fin r × Fin m ≃ Fin (r*m) := finProdFinEquiv

def owner (r m : ℕ) (i : Fin (r*m)) := ((pairIndex r m).symm i).1

def slot (r m : ℕ) (i : Fin (r*m)) := ((pairIndex r m).symm i).2

def repeatRows {A : Type*} (r : ℕ) (p : Fin m → A) (i : Fin (r*m)) :=
  p (slot r m i)

variable (p : Fin m → Law E) (r : ℕ)

def flatten (x : Fin r → Samples p) : Samples (repeatRows r p) :=
  fun i => x (owner r m i) (slot r m i)

def expand (y : Samples (repeatRows r p)) (j : Fin r) (i : Fin m) : Fin (p i).size :=
  Fin.cast (show (repeatRows r p (pairIndex r m (j,i))).size = (p i).size by
    simp [repeatRows,slot]) (y (pairIndex r m (j,i)))

def replicas : (Fin r → Samples p) ≃ Samples (repeatRows r p) where
  toFun := flatten p r
  invFun := expand p r
  left_inv x := by
    funext j i
    apply Fin.ext
    simp [expand,flatten,owner,slot]
    exact congrArg (fun w => (x j w).val) (congrArg Prod.snd
      ((pairIndex r m).symm_apply_apply (j,i)))
  right_inv y := by
    funext i
    apply Fin.ext
    simp [flatten,expand,owner,slot]
    exact congrArg (fun w => (y w).val) ((pairIndex r m).apply_symm_apply i)

theorem group_sum {V : Type*} [AddCommMonoid V] (g : ∀ i, Fin (p i).size → V)
    (j : Fin r) (y : Samples (repeatRows r p)) :
    ∑ i ∈ members (owner r m) j, g (slot r m i) (y i) =
      ∑ a, g a ((replicas p r).symm y j a) := by
  obtain ⟨x,rfl⟩ := (replicas p r).surjective y
  rw [Equiv.symm_apply_apply,members,sum_filter]
  let H (w : Fin r × Fin m) := if w.1 = j then g w.2 (x w.1 w.2) else 0
  refine Eq.trans (b := ∑ w, H w) ?_ ?_
  · exact Fintype.sum_equiv (pairIndex r m).symm _ H fun _ => rfl
  rw [Fintype.sum_prod_type]
  simp [H]

def batch : Measure (Fin r → Samples p) := Measure.pi fun _ => Narrow.copies p

theorem instance_mass (x : Fin r → Samples p) :
    (Narrow.copies (repeatRows r p)) {(replicas p r) x} = batch p r {x} := by
  rw [batch,Measure.pi_singleton,Narrow.copies,Measure.pi_singleton]
  let H (a : Fin r × Fin m) := (p a.2).mass {x a.1 a.2}
  refine Eq.trans (b := ∏ a, H a) ?_ ?_
  · exact Fintype.prod_equiv (pairIndex r m).symm _ H fun _ => rfl
  rw [Fintype.prod_prod_type]
  exact prod_congr rfl fun j _ => (Measure.pi_singleton _ _).symm

theorem expand_law :
    MeasurePreserving (replicas p r).symm (Narrow.copies (repeatRows r p)) (batch p r) := by
  refine ⟨measurable_of_finite _,?_⟩
  apply Measure.ext_of_singleton
  intro x
  rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton _)]
  have h : (replicas p r).symm ⁻¹' {x} = {(replicas p r) x} := by
    ext
    exact (replicas p r).symm_apply_eq
  rw [h,instance_mass]

theorem group_law (j : Fin r) :
    MeasurePreserving (fun y => (replicas p r).symm y j)
      (Narrow.copies (repeatRows r p)) (Narrow.copies p) :=
  (measurePreserving_eval (fun _ => Narrow.copies p) j).comp (expand_law p r)

end CutOverlaps.Dictionary.Packet
