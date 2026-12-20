import DependentRotations.WeakFirstNet

/-!
# Inverse and commutator products at the same block length
-/

noncomputable section
namespace DependentRotations.Mixing
open scoped commutatorElement

variable {K α : Type*} [Group K] [DecidableEq α] {H : Subgroup K} {v : α → K}
  {b m n : ℕ} {x y : K}

theorem validRatio.swap {p : List α × List α} (hp : validRatio H v p) :
    validRatio H v p.swap := by
  refine ⟨hp.1.symm, hp.2.1.symm, ?_⟩
  simpa only [rawRatio, Prod.fst_swap, Prod.snd_swap, mul_inv_rev, inv_inv]
    using H.inv_mem hp.2.2

omit [DecidableEq α] in
theorem ratioProd_reverse_swap {U : Type*} (a : U → K) (l : List (U × U)) :
    ratioProd a (l.reverse.map Prod.swap) = (ratioProd a l)⁻¹ := by
  induction l with
  | nil => simp [ratioProd]
  | cons p l ih =>
    simp only [ratioProd, List.reverse_cons, List.map_append, List.prod_append,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, Prod.fst_swap,
      Prod.snd_swap, mul_inv_rev, inv_inv] at ih ⊢
    rw [ih]

theorem FixedProduct.inv (hx : FixedProduct H v b m x) :
    FixedProduct H v b m x⁻¹ := by
  obtain ⟨l,hl,hv,rfl⟩ := hx
  refine ⟨l.reverse.map Prod.swap, by simpa using hl, ?_, ratioProd_reverse_swap _ _⟩
  intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  exact (hv q (List.mem_reverse.mp hq)).swap

theorem FixedProduct.commutator (hx : FixedProduct H v b m x)
    (hy : FixedProduct H v b m y) : FixedProduct H v b (4*m) ⁅x,y⁆ := by
  rw [commutatorElement_def]
  exact ((((hx.mul hy).mul hx.inv).mul hy.inv)).mono (by omega)

end DependentRotations.Mixing
