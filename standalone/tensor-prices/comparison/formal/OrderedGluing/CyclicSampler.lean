module

public import OrderedGluing.CyclicEnergy

@[expose] public section

/-!
# Decomposing a full-support law into a shifted part and a remainder

This construction only uses repeated addition in the two directions.
No scalar multiplication on the support is required.
-/

noncomputable section
namespace OrderedPhases.Power.Residues

variable {n : ℕ} [NeZero n] {X J D : Type} [AddCommGroup X] [AddCommGroup D]

def shift (n : ℕ) [NeZero n] (h k : X) (p : Bool × X) (t u : ZMod n) : X :=
  if p.1 then p.2 + (t.val • h + u.val • k) else p.2

def chosen (R : J → X →+ D) (k : X) (j : J) : Prop := R j k = 0

theorem split (n : ℕ) [NeZero n] (R : J → X →+ D) (h k : X)
    (hs : ∀ j, R j h = 0 ∨ R j k = 0) :
    Splits (fun j => R j) (chosen R k) (shift n h k) 0 where
  first j hj p t u := by
    unfold chosen at hj
    simp only [shift, apply_ite (R j), map_add, map_nsmul, hj, smul_zero]
  second j hj p t u := by
    have he := (hs j).resolve_right hj
    simp only [shift, apply_ite (R j), map_add, map_nsmul, he, smul_zero]

variable [Fintype X] (μ : Law X) (τ : ℝ) (ht : 0 ≤ τ) (hm : ∀ x, τ ≤ μ.mass x)

def commands : Law (Bool × X) where
  mass p := if p.1 then τ else μ.mass p.2 - τ
  nonneg p := by split; exact ht; exact sub_nonneg.mpr (hm _)
  total := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [Bool.false_eq_true, ite_true, ite_false, Finset.sum_sub_distrib, μ.total]
    ring

theorem sample (n : ℕ) [NeZero n] (h k : X) :
    Samples (shift n h k) (uniform n) μ (commands μ τ ht hm) := by
  intro g
  have e (t u : ZMod n) :
      average (commands μ τ ht hm) (fun p => g (shift n h k p t u)) = average μ g := by
    have he : ∑ x : X, (τ : ℂ) * g (x + (t.val • h + u.val • k)) = ∑ x, (τ : ℂ) * g x :=
      Fintype.sum_equiv (Equiv.addRight _) _ _ (fun x => rfl)
    rw [average, Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [commands, shift, ite_true, Bool.false_eq_true, ite_false,
      Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib, he, average]
    ring
  rw [average_swap _ _ (fun p t => average (uniform n) (fun u => g (shift n h k p t u)))]
  have ht' (t : ZMod n) :
      average (commands μ τ ht hm) (fun p =>
        average (uniform n) (fun u => g (shift n h k p t u))) = average μ g := by
    rw [average_swap _ _ (fun p u => g (shift n h k p t u))]
    simp_rw [e, average_const]
  simp_rw [ht', average_const]

omit [AddCommGroup X] in
theorem average_cap (r : ℝ) :
    avg (commands μ τ ht hm) (fun c => if c.1 then 1-r else 1) =
      1 - Fintype.card X * τ * r := by
  rw [avg, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [commands, ite_true, Bool.false_eq_true, ite_false, mul_one, Finset.sum_sub_distrib,
    μ.total, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

end OrderedPhases.Power.Residues
