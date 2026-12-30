import PrimeObstruction.FourEvaluation

noncomputable section
namespace PrimeObstruction.Integral.Four

open Finset Sum

variable (w : Signed Row)

lemma expansion (π : Equiv.Perm (Fin 4)) (l : Probe) (A : List (Row → ZMod 2)) :
    ((expand π l).map fun z => coefficient (A ++ z.map (basis (ZMod 2))) w).sum =
      coefficient (A ++ pull (permutation π) ((l.map π).map (basis (ZMod 2)))) w := by
  induction l generalizing A with
  | nil => simp [expand, pull]
  | cons i l ih =>
    have he (z : Row) : ((push z (expand π l)).map
        fun s => coefficient (A ++ s.map (basis (ZMod 2))) w).sum =
        coefficient (A ++ basis (ZMod 2) z ::
          pull (permutation π) ((l.map π).map (basis (ZMod 2)))) w := by
      rw [sum_push]
      simpa only [List.map_cons, List.append_assoc, List.singleton_append] using
        ih (A ++ [basis (ZMod 2) z])
    have hp : basis (ZMod 2) (π i) ∘ permutation π =
        basis (ZMod 2) (inl i) + basis (ZMod 2) (inr (π i)) := by
      funext z
      cases z <;> simp [basis, permutation]
    rw [expand, List.map_append, List.sum_append, he, he, ← lin]
    simp only [pull, List.map_cons, hp]

def total (w : Signed Row) (A : Terms) : ZMod 2 := (A.map (eval w)).sum

lemma implies_zero {α : Type*} {S : List α} {g : α → Terms}
    (h : ∀ x ∈ S, total w (g x) = 0) : total w (S.flatMap g) = 0 := by
  induction S with
  | nil => simp [total]
  | cons a S ih =>
    have ha := h a List.mem_cons_self
    have ht := ih fun x hx => h x (.tail a hx)
    rw [List.flatMap_cons]
    unfold total at *
    rw [List.map_append, List.sum_append, ha, ht, add_zero]

theorem left_zero (h : PassesFull (ZMod 2) 4 w) : total w left = 0 := by
  apply implies_zero
  intro t ht
  have e := List.all_eq_true.mp legal_tests t ht
  obtain ⟨hin,hqs⟩ := Bool.and_eq_true_iff.mp e
  have hi : Function.Injective t.1 := fun i j => of_decide_eq_true hin i j
  let π : Equiv.Perm (Fin 4) := Equiv.ofBijective _ hi.bijective_of_finite
  apply implies_zero
  intro q hq
  obtain ⟨hn,hl⟩ := of_decide_eq_true (List.all_eq_true.mp hqs q hq)
  exact (expansion w π q []).trans
    (h π (q.map π) (by simpa using hn) (by simpa using hl))

end PrimeObstruction.Integral.Four
