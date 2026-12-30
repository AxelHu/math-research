module

public import PricePolar.Ordinary

/-! Pullbacks and tests along lists of arbitrary directions. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Polar

open AddMonoidAlgebra

variable {G H A : Type*} [AddCommGroup G] [AddCommGroup H] [AddCommGroup A]
variable {ι : Type*} [Fintype ι] {d : ℕ}


theorem eval_pullback (f : H → A) (T : G →+ H) (v : Table ℤ G) :
    eval (f ∘ T) v = eval f (push ℤ T v) := by
  have h : eval (f ∘ T) =
      (eval f).comp (push ℤ T).toAddMonoidHom.toIntLinearMap := by
    apply eval_ext
    intro x
    change eval f (push ℤ T (pt ℤ x)) = _
    rw [push_pt,eval_pt]
    rfl
  rw [h]
  rfl

theorem dd_pullback (f : H → A) (T : G →+ H) (v : Fin d → G) :
    dd d (f ∘ T) v = dd d f (fun i => T (v i)) := by
  simp only [dd,eval_pullback,map_prod,push_step]

theorem dd_vanish (f : G → A) (v : Fin d → G) (h : ∃ i, v i = 0) :
    dd d f v = 0 := by
  obtain ⟨i,hi⟩ := h
  have ht : step ℤ (v i) = 0 := by rw [hi,step,pt_zero,sub_self]
  rw [dd,Finset.prod_eq_zero (Finset.mem_univ i) ht,map_zero]

theorem dd_sum (f : ι → G → A) (v : Fin d → G) :
    dd d (fun x => ∑ i, f i x) v = ∑ i, dd d (f i) v := by
  have he (x : Table ℤ G) : eval (fun y => ∑ i, f i y) x = ∑ i, eval (f i) x := by
    induction x using table_ind with
    | point y => simp only [eval_pt]
    | add a b h k => simp only [map_add,h,k,Finset.sum_add_distrib]
    | smul a b h => simp only [map_smul,h,Finset.smul_sum]
  exact he _

theorem dd_sub (f g : G → A) (v : Fin d → G) :
    dd d (f-g) v = dd d f v - dd d g v := by
  simp only [dd,eval_minus,LinearMap.sub_apply]

theorem dd_local {B D : Type*} [AddCommGroup B] [AddCommGroup D]
    (L : ι → G →+ H) (U : ι → B →+ D) (T : Fin d → G →+ B)
    (m : ι → Fin d → H → D) (ht : ∀ i k x, U i (T k x) = m i k (L i x))
    (f : B → A) (hf : Local U f) :
    Local (fun i => axes d (L i)) (fun x : Fin d → G => dd d f (fun k => T k (x k))) := by
  obtain ⟨h,hh⟩ := hf
  have he : f = fun y => ∑ i, (h i ∘ U i) y := funext hh
  refine ⟨fun i a => dd d (h i) (fun k => m i k (a k)),fun v => ?_⟩
  dsimp only
  rw [he,dd_sum (fun i => h i ∘ U i)]
  simp only [dd_pullback,ht]
  rfl

end PhasePrices.Polar
