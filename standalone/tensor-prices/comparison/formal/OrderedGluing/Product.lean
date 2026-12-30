module

public import OrderedGluing.Fibre

@[expose] public section

/-!
# Product compatibility of conditional sampling

Only the laws and the resampling rows are products. The complex
observable g in the main identity is completely unrestricted.
-/

noncomputable section
open scoped ComplexConjugate

namespace OrderedPhases.Power.Link

variable {X A I : Type} (K : X → A)

def allKeys (x : I → X) (i : I) := K (x i)

def separate (I : Type) : (I → Link K) ≃ Link (allKeys (I := I) K) where
  toFun p := ⟨(fun i => fst (p i), fun i => snd (p i)), funext fun i => (p i).property⟩
  invFun p i := ⟨(fst p i, snd p i), congrFun p.property i⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype X] [Fintype I] [DecidableEq I] [DecidableEq A]
  (μ : I → Law X) (hm : ∀ i x, 0 < (μ i).mass x)

def allRows (x y : I → X) := ∏ i, row K (μ i) (x i) (y i)

include hm in
theorem product_kernel : Kernel (jointLaw μ) (allKeys K) (allRows K μ) where
  total x := by
    unfold allRows
    rw [← Fintype.prod_sum (fun i y => row K (μ i) (x i) y)]
    exact Finset.prod_eq_one (fun i _ => (kernel K (μ i) (hm i)).total _)
  balance x y := by
    simp only [jointLaw, allRows, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun i _ => (kernel K (μ i) (hm i)).balance _ _)
  stable x y he := by
    funext z
    exact Finset.prod_congr rfl (fun i _ =>
      congrFun ((kernel K (μ i) (hm i)).stable _ _ (congrFun he i)) _)
  zero x y he := by
    have hn : ¬ ∀ i, K (x i) = K (y i) := fun h => he (funext h)
    obtain ⟨i, hi⟩ := not_forall.mp hn
    exact Finset.prod_eq_zero (Finset.mem_univ i) ((kernel K (μ i) (hm i)).zero _ _ hi)

def laws (i : I) := law K (μ i) (hm i)

theorem product_coupling (g : (I → X) → ℂ) :
    average (jointLaw (laws K μ hm)) (fun p =>
      g (fun i => fst (p i)) * conj (g (fun i => snd (p i)))) =
    coupled (jointLaw μ) (allRows K μ) g := by
  let b (x y : I → X) : ℂ :=
    (((jointLaw μ).mass x * allRows K μ x y : ℝ) : ℂ) * (g x * conj (g y))
  have hz : ∀ x y, allKeys K x ≠ allKeys K y → b x y = 0 := by
    intro x y he
    simp [b, (product_kernel K μ hm).zero x y he]
  change _ = ∑ x, ∑ y, b x y
  rw [← sum_all _ b hz]
  apply Fintype.sum_equiv (separate K I)
  intro p
  have he : (jointLaw (laws K μ hm)).mass p =
      (jointLaw μ).mass (fun i => fst (p i)) *
        allRows K μ (fun i => fst (p i)) (fun i => snd (p i)) := by
    simp only [jointLaw, laws, law, allRows, Finset.prod_mul_distrib]
  dsimp only
  rw [he]
  rfl

end OrderedPhases.Power.Link
