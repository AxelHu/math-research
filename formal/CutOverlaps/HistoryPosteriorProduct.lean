import CutOverlaps.HistoryPosteriorSplit

/-! Independent coordinates may have different alphabets and laws.
These identities are used only for independent, non-identical targets. -/

noncomputable section
open Finset Real DistinctPressure.CollisionSum
open scoped Classical
namespace CutOverlaps.History.Posterior
open Components

variable {X C V G Z I A : Type*} [Fintype X] [Fintype G]
    {p : X → ℝ} {q : G → ℝ} {c : X → C} {z : G → X → Z}


namespace Product
variable [Fintype I] {Y : I → Type*} [∀ i, Fintype (Y i)]
    {u : ∀ i, Y i → ℝ}

def law (u : ∀ i, Y i → ℝ) (x : ∀ i, Y i) := ∏ i, u i (x i)

def labels (v : ∀ i, Y i → V) (x : ∀ i, Y i) (i : I) := v i (x i)

variable (hp : ∀ i j, 0 < u i j) (total : ∀ i, ∑ j, u i j = 1)

include hp in
omit [∀ i, Fintype (Y i)] in
theorem positive (x : ∀ i, Y i) : 0 < law u x :=
  prod_pos fun i _ => hp i _

include total in
theorem mass_one : ∑ x, law u x = 1 := by
  simpa only [total,prod_const_one,law] using (Fintype.prod_sum (κ := Y) u).symm

include total in
theorem single (i : I) (f : Y i → ℝ) :
    ∑ x, law u x * f (x i) = ∑ a, u i a * f a := by
  let g := Function.update (fun j (_ : Y j) => (1:ℝ)) i f
  have same : g i = f := Function.update_self _ _ _
  have other (j) (h : j ≠ i) : g j = fun _ => 1 := Function.update_of_ne h _ _
  calc
    _ = ∑ x : ∀ j, Y j, ∏ j, (u j (x j) * g j (x j)) := by
      refine sum_congr rfl fun x _ => ?_
      rw [prod_mul_distrib]
      have aux : ∏ j, g j (x j) = f (x i) := by
        rw [prod_eq_single_of_mem i (mem_univ i) (fun j _ ne => by rw [other j ne]),same]
      rw [aux]
      rfl
    _ = ∏ j, ∑ a, u j a * g j a :=
      (Fintype.prod_sum (κ := Y) (fun j a => u j a * g j a)).symm
    _ = _ := by
      rw [prod_eq_single_of_mem i (mem_univ i) (fun j _ ne => by
        simp only [other j ne,mul_one,total]),same]

theorem mass_labels (u : ∀ i, Y i → ℝ) (v : ∀ i, Y i → V) (x : ∀ i, Y i) :
    mass (law u) (labels v) x = ∏ i, mass (u i) (v i) (x i) := by
  let h := fun i (a : Y i) => if v i a = v i (x i) then u i a else 0
  have eq (i : I) : mass (u i) (v i) (x i) = ∑ a, h i a := by
    simp only [mass,h,sum_filter]
  simp only [eq]
  rw [Fintype.prod_sum (κ := Y),mass,sum_filter]
  refine sum_congr rfl fun y _ => ?_
  by_cases he : ∀ i, v i (y i) = v i (x i) <;>
    simp only [h,Fintype.prod_ite_zero,law,labels,funext_iff,he,if_true,if_false]
  rw [if_pos (show ∀ _ : I, True from fun _ => trivial)]

include hp total

theorem entropy_labels (v : ∀ i, Y i → V) :
    entropy (law u) (labels v) = ∑ i, entropy (u i) (v i) := by
  have hs (x : ∀ i, Y i) : log (mass (law u) (labels v) x) =
      ∑ i, log (mass (u i) (v i) (x i)) := by
    rw [mass_labels,log_prod (fun i _ => (mass_pos (hp i) (v i) (x i)).ne')]
  have hm (i : I) :
      ∑ x, law u x * log (mass (u i) (v i) (x i)) =
      ∑ a, u i a * log (mass (u i) (v i) a) :=
    single total i (fun a => log (mass (u i) (v i) a))
  simp only [entropy,hs,mul_sum]
  rw [sum_comm]
  simp only [hm,←sum_div,←sum_neg_distrib]

theorem conditional_labels (c : ∀ i, Y i → C) (v : ∀ i, Y i → V) :
    conditional (law u) (labels c) (labels v) =
      ∑ i, conditional (u i) (c i) (v i) := by
  have eq : entropy (law u) (fun x => (labels c x,labels v x)) =
      entropy (law u) (labels (fun i a => (c i a,v i a))) := by
    apply entropy_same
    intro x y
    simp only [Prod.mk.injEq,labels,funext_iff,forall_and]
  simp only [conditional,eq,entropy_labels hp total,sum_sub_distrib]

end Product

end CutOverlaps.History.Posterior
