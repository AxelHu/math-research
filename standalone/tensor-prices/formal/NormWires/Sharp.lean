module

public import NormWires.Correction
public import NormWires.Parity

@[expose] public section

/-!
# Sharpness in the abstract monoid problem

Use one real coordinate for the original witness and one for each probe,
with the maximum distance. Assign alternating unit slopes to the labels.
A signed product of these labels lies within distance one of a point on
the witness axis at distance equal to the uniform budget. Any additive
one-Lipschitz witness killing the labels vanishes on that product, so
its gap along the axis is at most one. This is an abstract obstruction.
It makes no claim that the example is realized by tensors.
-/

noncomputable section

namespace NormWires.Sharp

open Finset

variable {I : Type*} [DecidableEq I] [Fintype I]

/-- The group law is addition of all real coordinates, written multiplicatively. -/
abbrev Model (I : Type*) := Multiplicative (ℝ × (Finset I → ℝ))

def axis (u : Model I) : ℝ := u.toAdd.1

def probe (B : Finset I) (u : Model I) : ℝ := u.toAdd.2 B

def cost (u v : Model I) : ℝ :=
  max |axis u - axis v| (univ.sup' univ_nonempty fun B => |probe B u - probe B v|)

def label (S : Finset I) : Model I :=
  Multiplicative.ofAdd ((-1 : ℝ)^S.card, fun B => response B S)

/-- A pure displacement of the first coordinate. -/
def endpoint (I : Type*) [Fintype I] : Model I :=
  Multiplicative.ofAdd (budget (Fintype.card I),0)

omit [DecidableEq I] in
theorem axis_admissible : Admissible (cost (I := I)) axis :=
  ⟨fun _ _ => rfl,fun _ _ => le_max_left _ _⟩

omit [DecidableEq I] in
theorem probe_admissible (B : Finset I) : Admissible cost (probe B) := by
  refine ⟨fun _ _ => rfl,fun u v => ?_⟩
  exact (le_sup' (fun A => |probe A u - probe A v|) (mem_univ B)).trans (le_max_right _ _)

omit [Fintype I] in
theorem label_slope (S : Finset I) : |axis (label S)| = 1 := by
  change |(-1 : ℝ)^S.card| = 1
  rw [abs_pow,abs_neg,abs_one,one_pow]

omit [Fintype I] in
theorem label_response (S B : Finset I) :
    probe B (label S) = if S ⊆ B then 0 else 1 := rfl

omit [DecidableEq I] in
theorem endpoint_invisible (B : Finset I) : probe B 1 = probe B (endpoint I) := rfl

def factor (S : Finset I) : Model I :=
  let u := label S ^ (probes S).card
  if (-1 : ℝ)^S.card = 1 then u else u⁻¹

def comparison (I : Type*) [DecidableEq I] [Fintype I] : Model I :=
  ∏ S ∈ supports I, factor S

variable {g : Model I → ℝ}

omit [DecidableEq I] in
theorem value_one (hg : Admissible cost g) : g 1 = 0 := by
  have he := hg.mul 1 1
  rw [one_mul] at he
  linarith

omit [DecidableEq I] in
theorem value_pow (hg : Admissible cost g) (u : Model I) (k : ℕ) :
    g (u^k) = k * g u := by
  induction k with
  | zero => rw [pow_zero,value_one hg,Nat.cast_zero,zero_mul]
  | succ k ih => rw [pow_succ,hg.mul,ih,Nat.cast_succ,add_mul,one_mul]

theorem value_factor (hg : Admissible cost g) (S : Finset I) :
    g (factor S) = coeff S * g (label S) := by
  let u := label S ^ (probes S).card
  have hinv : g u⁻¹ = -g u := by
    apply eq_neg_of_add_eq_zero_left
    rw [← hg.mul,inv_mul_cancel,value_one hg]
  unfold factor coeff
  rcases neg_one_pow_eq_or ℝ S.card with he | he
  · simp only [he,ite_true,one_mul,value_pow hg]
  simp only [he,neg_one_mul]
  rw [ite_eq_right (by norm_num : (-1 : ℝ) ≠ 1),hinv]
  unfold u
  rw [value_pow hg,neg_mul]

theorem value_comparison (hg : Admissible cost g) :
    g (comparison I) = ∑ S ∈ supports I, coeff S * g (label S) := by
  unfold comparison
  induction supports I using Finset.induction_on with
  | empty => rw [prod_empty,value_one hg,sum_empty]
  | @insert a s ha ih => rw [prod_insert ha,hg.mul,value_factor hg,ih,sum_insert ha]

theorem comparison_axis (hm : 2 ≤ Fintype.card I) :
    axis (comparison I) = budget (Fintype.card I) - 1 := by
  rw [value_comparison axis_admissible,budget_eq hm,add_sub_cancel_left]
  refine sum_congr rfl fun S _ => ?_
  change (-1 : ℝ)^S.card * _ * (-1 : ℝ)^S.card = _
  rcases neg_one_pow_eq_or ℝ S.card with he | he <;> simp [he]

theorem comparison_cost (hm : 2 ≤ Fintype.card I) :
    cost (comparison I) (endpoint I) ≤ 1 := by
  refine max_le ?_ (sup'_le _ _ fun B _ => ?_)
  · rw [comparison_axis hm]
    change |budget (Fintype.card I) - 1 - budget (Fintype.card I)| ≤ 1
    rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_one]
  rw [value_comparison (probe_admissible B)]
  change |(∑ S ∈ supports I, coeff S * response B S) - 0| ≤ 1
  rw [sub_zero]
  exact parity_response hm B

theorem maximal_gap (hm : 2 ≤ Fintype.card I) (hg : Admissible cost g)
    (hz : ∀ S, 2 ≤ S.card → g (label S) = 0) :
    |g (endpoint I) - g 1| ≤ 1 := by
  have he : g (comparison I) = 0 := by
    rw [value_comparison hg]
    exact sum_eq_zero fun S hs => by rw [hz S (mem_supports.mp hs),mul_zero]
  rw [value_one hg,← he,abs_sub_comm]
  exact (hg.lip _ _).trans (comparison_cost hm)

/-- No smaller positive uniform denominator follows from admissibility
and the unit calibration hypotheses alone. -/
theorem lower_bound (hm : 2 ≤ Fintype.card I) {C : ℝ} (hC : 0 < C)
    (hg : Admissible cost g) (hz : ∀ S, 2 ≤ S.card → g (label S) = 0)
    (hgap : g (endpoint I) - g 1 = (axis (endpoint I) - axis (1 : Model I)) / C) :
    budget (Fintype.card I) ≤ C := by
  have he := maximal_gap hm hg hz
  rw [hgap] at he
  change |(budget (Fintype.card I) - 0) / C| ≤ 1 at he
  rw [sub_zero] at he
  exact (div_le_one hC).mp ((le_abs_self _).trans he)

end NormWires.Sharp
