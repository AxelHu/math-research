import DerivativeDecay.Decay
import Mathlib.Data.Fintype.BigOperators

/-!
# Actual word operators

Coordinates are read in the order in which symbols are prepended. The
first transition supplies the leftmost isometry in the twisted product.
-/

namespace DerivativeDecay

noncomputable section

open MeasureTheory

variable {X J E : Type*} [Fintype J]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

namespace Block

variable (T : Block X J E) (S : Block X (Fin n → J) E)

private theorem split_sum {V : Type*} [AddCommMonoid V] (f : (Fin (n + 1) → J) → V) :
    ∑ w, f w = ∑ j, ∑ v : Fin n → J, f (Fin.cons j v) := by
  let e : J × (Fin n → J) ≃ (Fin (n + 1) → J) := Fin.consEquiv (fun _ => J)
  rw [← Fintype.sum_equiv e (fun p => f (e p)) f (fun _ => rfl),
    Fintype.sum_prod_type]
  rfl

def extend : Block X (Fin (n + 1) → J) E where
  pre w x := S.pre (Fin.tail w) (T.pre (w 0) x)
  p x w := T.p x (w 0) * S.p (T.pre (w 0) x) (Fin.tail w)
  M x w := (S.M (T.pre (w 0) x) (Fin.tail w)).trans (T.M x (w 0))
  pos x w := mul_pos (T.pos _ _) (S.pos _ _)
  total x := by
    rw [split_sum]
    simp only [Fin.cons_zero, Fin.tail_cons, ← Finset.mul_sum, S.total, mul_one, T.total]

theorem extend_twist : (T.extend S).twist = T.twist ∘ S.twist := by
  funext F x
  rw [twist, split_sum]
  simp only [extend, Function.comp_apply, Fin.cons_zero, Fin.tail_cons, twist,
    LinearIsometryEquiv.trans_apply, map_sum, LinearIsometryEquiv.map_smul,
    Finset.smul_sum, mul_smul]

theorem extend_average (f : X → ℝ) :
    (T.extend S).average f = T.average (S.average f) := by
  funext x
  rw [average, split_sum]
  simp only [extend, Fin.cons_zero, Fin.tail_cons, average, Finset.mul_sum, mul_assoc]

def empty : Block X (Fin 0 → J) E where
  pre _ := id
  p _ _ := 1
  M _ _ := LinearIsometryEquiv.refl ℝ E
  pos _ _ := zero_lt_one
  total _ := by simp

def words : (n : ℕ) → Block X (Fin n → J) E
  | 0 => empty
  | n + 1 => T.extend (words n)

theorem words_twist (n : ℕ) : (T.words n).twist = T.twist^[n] := by
  induction n with
  | zero =>
    funext F x
    simp [words, empty, twist]
  | succ n ih => rw [words, extend_twist, ih, Function.iterate_succ']

theorem words_floor {u : ℝ} (hu : 0 < u) (hp : ∀ x j, u ≤ T.p x j)
    (n : ℕ) (x : X) (w : Fin n → J) : u ^ n ≤ (T.words n).p x w := by
  induction n generalizing x with
  | zero => exact (pow_zero u).le
  | succ n ih =>
    rw [pow_succ', words]
    exact mul_le_mul (hp _ _) (ih _ _) (pow_nonneg hu.le _) (T.pos _ _).le

variable [MeasurableSpace X] {μ : Measure X}

theorem Stationary.extend {T : Block X J E} {S : Block X (Fin n → J) E}
    (hT : T.Stationary μ) (hS : S.Stationary μ) : (T.extend S).Stationary μ where
  pre w := (hS.pre _).comp (hT.pre _)
  p w := (hT.p _).mul ((hS.p _).comp (hT.pre _))
  preserve f hf hf' := by
    have hm : Measurable (S.average f) :=
      Finset.measurable_sum _ fun j _ => (hS.p j).mul (hf.comp (hS.pre j))
    have hb (x : X) : S.average f x ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨Finset.sum_nonneg (fun j _ => mul_nonneg (S.pos _ _).le (hf' _).1), ?_⟩
      exact (Finset.sum_le_sum fun j _ =>
        mul_le_of_le_one_right (S.pos x j).le (hf' (S.pre j x)).2).trans (S.total x).le
    rw [T.extend_average, hT.preserve _ hm hb, hS.preserve _ hf hf']

theorem Stationary.words {T : Block X J E} (hT : T.Stationary μ) (n : ℕ) :
    (T.words n).Stationary μ := by
  induction n with
  | zero =>
    refine ⟨fun _ => measurable_id, fun _ => measurable_const, ?_⟩
    intro f _ _
    simp [Block.words, empty, average]
  | succ n ih => exact hT.extend ih


end Block

end
end DerivativeDecay
