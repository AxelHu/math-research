import AnalyticOverlaps.GuardStep

/-! A comparison traverses a selected edge for V backwards through
its predecessor and then forwards under U. Both sides use the same
intermediate marginal. Costs accumulate along the finite list. -/

noncomputable section
namespace AnalyticOverlaps.Guard

open Finset

variable {U X Y : Type*}

/-- Letters are ordered as in U⁻¹V acting on the output of V. -/
def compareMap (f : U → PartialEquiv Y X) (c : U × U) : PartialEquiv Y Y :=
  (f c.2).trans (f c.1).symm

def travel (f : U → PartialEquiv Y X) : List (U × U) → PartialEquiv Y Y
  | [] => PartialEquiv.refl _
  | c :: cs => (compareMap f c).trans (travel f cs)

lemma travel_nil (f : U → PartialEquiv Y X) :
    travel f [] = PartialEquiv.refl Y := rfl

lemma travel_cons (f : U → PartialEquiv Y X) (c : U × U) (cs : List (U × U)) :
    travel f (c::cs) = (compareMap f c).trans (travel f cs) := rfl

variable [Fintype X] [Fintype Y]

lemma travel_loss {f : U → PartialEquiv Y X} {a : Y → ℝ} {b : X → ℝ}
    (ha : ∀ y, 0 ≤ a y) (hb : ∀ x, 0 ≤ b x)
    (hab : ∑ y, a y = ∑ x, b x) {d : ℝ} (hf : ∀ u, loss (f u) a b ≤ d)
    (cs : List (U × U)) : loss (travel f cs) a a ≤ 2*cs.length*d := by
  induction cs with
  | nil =>
    simp [travel_nil, loss, share]
  | cons c cs ih =>
    have h : loss (compareMap f c) a a ≤ d + d := by
      apply (loss_trans (f c.2) (f c.1).symm hb).trans
      rw [loss_symm _ hab]
      exact add_le_add (hf _) (hf _)
    rw [travel_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    apply (loss_trans _ _ ha).trans
    exact (add_le_add h ih).trans_eq (by ring)

variable [Fintype U] [DecidableEq X] [Nonempty Y]

def selected (p : U → Y → X) (w : U → Y → ℝ) (hw : ∀ u y, 0 ≤ w u y)
    (u : U) : PartialEquiv Y X := branch (p u) (w u) (hw u)

omit [Fintype U] [Fintype X] in
/-- A selected elementary edge uses two genuine transitions from
a common predecessor. The assertion also applies to the inverse word. -/
theorem compare_support {p : U → Y → X} {w : U → Y → ℝ}
    (hw : ∀ u y, 0 ≤ w u y) (c : U × U) (y : Y)
    (hy : y ∈ (compareMap (selected p w hw) c).source) :
    let z := compareMap (selected p w hw) c y
    0 < w c.2 y ∧ 0 < w c.1 z ∧ p c.2 y = p c.1 z := by
  have h1 : y ∈ (selected p w hw c.2).source := hy.1
  have h2 : selected p w hw c.2 y ∈ (selected p w hw c.1).target := hy.2
  exact ⟨branch_positive _ _ _ h1,
    branch_positive _ _ _ ((selected p w hw c.1).map_target h2),
    ((selected p w hw c.1).right_inv h2).symm⟩

lemma small_step {p : U → Y → X} {w : U → Y → ℝ} {q : U → ℝ}
    (hw : ∀ u y, 0 ≤ w u y) (hq : ∀ u, 0 < q u)
    (h1 : ∑ y, marginal w y = 1) {a d : ℝ} (ha : 0 < a)
    (hd : 0 < d) (had : a*d ≤ 4) (hmin : ∀ u, a ≤ q u)
    (hcost : stepCost p w q ≤ (a*d)^2 / 16) (u : U) :
    loss (selected p w hw u) (marginal w) (marginal (previous p w)) ≤ d := by
  let r := a*d/8
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ 1/2 := by unfold r; linarith
  have h := step_loss p hw hq h1 u hr.le hr'
  apply le_of_mul_le_mul_left _ (mul_pos hr (hq u))
  apply h.trans
  calc
    _ ≤ (a*d)^2/16 + 4*r^2 := add_le_add hcost le_rfl
    _ = r*a*d := by unfold r; ring
    _ ≤ r*q u*d := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hmin u) hr.le) hd.le

theorem travel_of_small_step {p : U → Y → X} {w : U → Y → ℝ} {q : U → ℝ}
    (hw : ∀ u y, 0 ≤ w u y) (hq : ∀ u, 0 < q u)
    (h1 : ∑ y, marginal w y = 1) {a d : ℝ} (ha : 0 < a)
    (hd : 0 < d) (had : a*d ≤ 4) (hmin : ∀ u, a ≤ q u)
    (hcost : stepCost p w q ≤ (a*d)^2 / 16)
    (cs : List (U × U)) :
    loss (travel (selected p w hw) cs) (marginal w) (marginal w) ≤ 2*cs.length*d :=
  travel_loss (marginal_nonneg hw) (marginal_nonneg (previous_nonneg p hw))
    (previous_mass p w) (small_step hw hq h1 ha hd had hmin hcost) cs

end AnalyticOverlaps.Guard
