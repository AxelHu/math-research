module

public import OrderedGluing.Block
public import OrderedGluing.Example
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Uniform shifts inside a full-support law

The flag is true with probability 27τ. In that part of the law a
uniform point of the support may be shifted by two independent,
uniform elements in complementary directions. The other part of the
law needs no normalization, even at τ = 1/27.
-/

noncomputable section
namespace OrderedPhases.Power.Six

abbrev Command := Bool × X

theorem card_F : Fintype.card F = 3 := ZMod.card 3

theorem card_X : Fintype.card X = 27 := by
  simp only [X, Fintype.card_prod, card_F]

def uniform : Law F where
  mass _ := 1/3
  nonneg _ := by norm_num
  total := by simp

variable (μ : Law X) (τ : ℝ) (ht : 0 < τ) (hm : ∀ x, τ ≤ μ.mass x)

def commands : Law Command where
  mass p := if p.1 then τ else μ.mass p.2 - τ
  nonneg p := by split; exact ht.le; exact sub_nonneg.mpr (hm _)
  total := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [Bool.false_eq_true, ite_true, ite_false, Finset.sum_sub_distrib, μ.total]
    ring

def disp (t u : F) : X := (t+u, t-u, u-t)

def shift (p : Command) (t u : F) : X :=
  if p.1 then p.2 + disp t u else p.2

def first (j : J) : Prop := 1 - j.val.1 + j.val.2 = 0

theorem split : Splits readout first shift 0 where
  first j hj p t u := by
    unfold shift
    split
    · simp only [readout, disp, Prod.fst_add, Prod.snd_add]
      unfold first at hj
      linear_combination u * hj
    rfl
  second j hj p t u := by
    have h : ∀ i : J, first i ∨ 1 + i.val.1 - i.val.2 = 0 := by
      unfold first
      decide
    have hh := (h j).resolve_left hj
    unfold shift
    split
    · simp only [readout, disp, Prod.fst_add, Prod.snd_add]
      linear_combination t * hh
    rfl

theorem sample : Samples shift uniform μ (commands μ τ ht hm) := by
  intro g
  have h (t u : F) :
      average (commands μ τ ht hm) (fun p => g (shift p t u)) = average μ g := by
    have he : ∑ x : X, (τ : ℂ) * g (x + disp t u) = ∑ x, (τ : ℂ) * g x :=
      Fintype.sum_equiv (Equiv.addRight (disp t u)) _ _ (fun x => rfl)
    rw [average, Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [commands, shift, ite_true, Bool.false_eq_true, ite_false,
      Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib, he, average]
    ring
  rw [average_swap _ uniform (fun p t => average uniform (fun u => g (shift p t u)))]
  have ht' (t : F) :
      average (commands μ τ ht hm) (fun p => average uniform (fun u => g (shift p t u))) =
      average μ g := by
    rw [average_swap _ uniform (fun p u => g (shift p t u))]
    simp_rw [h, average_const]
  simp_rw [ht', average_const]

theorem command_avg (r : ℝ) :
    avg (commands μ τ ht hm) (fun c => if c.1 then 1-r/27 else 1) = 1-τ*r := by
  rw [avg, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [commands, ite_true, Bool.false_eq_true, ite_false, mul_one, Finset.sum_sub_distrib,
    μ.total, Finset.sum_const, Finset.card_univ, card_X, nsmul_eq_mul]
  push_cast
  ring

end OrderedPhases.Power.Six
