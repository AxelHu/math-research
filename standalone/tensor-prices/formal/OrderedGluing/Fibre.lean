module

public import OrderedGluing.Variance
public import OrderedGluing.Pair

@[expose] public section

/-!
# Conditional sampling on a finite fiber

Only occupied fibers are used as denominators. An atom (x,y) has
weight μ(x) μ(y) / μ[K = K(x)], at least μ(x) μ(y).
-/

noncomputable section

namespace OrderedPhases.Power.Link

variable {X A : Type} [Fintype X] [DecidableEq A] (K : X → A)

theorem sum_all {B : Type} [AddCommMonoid B] (f : X → X → B)
    (hz : ∀ x y, K x ≠ K y → f x y = 0) :
    ∑ p : Link K, f (fst p) (snd p) = ∑ x, ∑ y, f x y := by
  let R : X × X → Prop := fun p => K p.1 = K p.2
  have hn : ∑ p : {p // ¬ R p}, f p.val.1 p.val.2 = 0 :=
    Finset.sum_eq_zero (fun p _ => hz _ _ p.property)
  have ht := Fintype.sum_subtype_add_sum_subtype R (fun p => f p.1 p.2)
  rw [hn, add_zero, Fintype.sum_prod_type] at ht
  exact ht

variable (μ : Law X)

def fiber (x : X) := ∑ y, if K x = K y then μ.mass y else 0

def row (x y : X) := if K x = K y then μ.mass y / fiber K μ x else 0

theorem fiber_pos (hm : ∀ x, 0 < μ.mass x) (x : X) : 0 < fiber K μ x := by
  refine (hm x).trans_le ?_
  have hl := Finset.single_le_sum (s := Finset.univ)
    (f := fun y => if K x = K y then μ.mass y else 0)
    (fun y _ => by split; exact μ.nonneg _; exact le_rfl) (Finset.mem_univ x)
  simpa only [fiber, eq_self, ite_true] using hl

theorem fiber_le (x : X) : fiber K μ x ≤ 1 := by
  refine le_trans (Finset.sum_le_sum ?_) μ.total.le
  intro y _
  split
  · exact le_rfl
  exact μ.nonneg _

theorem kernel (hm : ∀ x, 0 < μ.mass x) : Kernel μ K (row K μ) where
  total x := by
    calc
      _ = fiber K μ x / fiber K μ x := by
        conv_rhs => lhs; rw [fiber]
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro y _
        unfold row
        split <;> simp
      _ = 1 := div_self (fiber_pos K μ hm x).ne'
  balance x y := by
    by_cases he : K x = K y
    · have hp : fiber K μ x = fiber K μ y := by simp [fiber, he]
      simp only [row, ite_eq_left he, ite_eq_left he.symm, hp, ← mul_div_assoc]
      rw [mul_comm]
    simp [row, he, Ne.symm he]
  stable x y he := by
    funext z
    simp [row, fiber, he]
  zero x y he := ite_eq_right he

def law (hm : ∀ x, 0 < μ.mass x) : Law (Link K) where
  mass p := μ.mass (fst p) * row K μ (fst p) (snd p)
  nonneg p := by
    apply mul_nonneg (μ.nonneg _)
    rw [row, ite_eq_left (show K (fst p) = K (snd p) from p.property)]
    exact div_nonneg (μ.nonneg _) (fiber_pos K μ hm _).le
  total := by
    rw [sum_all K (fun x y => μ.mass x * row K μ x y)
      (fun x y he => by simp only [(kernel K μ hm).zero _ _ he, mul_zero])]
    simp only [← Finset.mul_sum, (kernel K μ hm).total, mul_one, μ.total]

theorem law_floor {τ : ℝ} (ht : 0 < τ) (hf : ∀ x, τ ≤ μ.mass x)
    (hm : ∀ x, 0 < μ.mass x) (p : Link K) : τ^2 ≤ (law K μ hm).mass p := by
  change τ^2 ≤ μ.mass (fst p) * row K μ (fst p) (snd p)
  rw [sq, row, ite_eq_left (show K (fst p) = K (snd p) from p.property)]
  apply mul_le_mul (hf _) _ ht.le (μ.nonneg _)
  exact (le_div_iff₀ (fiber_pos K μ hm _)).mpr
    ((mul_le_of_le_one_right ht.le (fiber_le K μ _)).trans (hf _))

end OrderedPhases.Power.Link
