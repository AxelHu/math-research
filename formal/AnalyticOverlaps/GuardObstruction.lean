import AnalyticOverlaps.GuardCore
import AnalyticOverlaps.GuardWords

/-! Link the information increment to a small connected two-cycle core.
The words describe arbitrary finite products of elementary comparisons.
No incoming or outgoing distributional closeness is assumed. -/

noncomputable section
namespace AnalyticOverlaps.Guard
open Finset
open scoped Classical

variable {Y : Type*} [Fintype Y]

def arrows (F : Bool → PartialEquiv Y Y) : Finset (Bool × Y) :=
  univ.filter fun e => e.2 ∈ (F e.1).source

def destination (F : Bool → PartialEquiv Y Y) (e : Bool × Y) := F e.1 e.2

lemma arrow_weight (F : Bool → PartialEquiv Y Y) (w : Y → ℝ) :
    (∑ e ∈ arrows F, min (w e.2) (w (destination F e))) =
      (∑ y, share (F false) w w y) + ∑ y, share (F true) w w y := by
  unfold arrows
  rw [sum_filter, Fintype.sum_prod_type, Fintype.sum_bool]
  exact add_comm _ _

def short [DecidableEq Y] (F : Bool → PartialEquiv Y Y) (R : ℕ) :=
  HasCore Prod.snd (destination F) (arrows F) (4*R+2)

variable [DecidableEq Y]

theorem short_of_small_loss (F : Bool → PartialEquiv Y Y) {w : Y → ℝ}
    (hw : ∀ y, 0 ≤ w y) (h1 : ∑ y, w y = 1)
    {R : ℕ} (hR : 2^R * Fintype.card Y < 3^R)
    (h : ∀ s, loss (F s) w w ≤ 1/10) : short F R := by
  apply core_of_mass _ _ _ hw hR
  rw [arrow_weight]
  have hf := h false
  have ht := h true
  unfold loss at hf ht
  linarith

variable {U X : Type*} [Fintype U] [Fintype X] [DecidableEq X] [Nonempty Y]

/-- The small-core conclusion concerns only arrows with witnesses in
the actual joint table. Ambiguous predecessors need never be inverted
outside the selected domains. -/
theorem core_of_small_step (p : U → Y → X) {w : U → Y → ℝ} {q : U → ℝ}
    (hw : ∀ u y, 0 ≤ w u y) (hq : ∀ u, 0 < q u) (h1 : ∑ y, marginal w y = 1)
    {R : ℕ} (hR : 2^R * Fintype.card Y < 3^R)
    (cs : Bool → List (U × U)) {a d : ℝ} (ha : 0 < a)
    (hd : 0 < d) (had : a*d ≤ 4) (hmin : ∀ u, a ≤ q u)
    (hcs : ∀ s, 2*(cs s).length*d ≤ 1/10)
    (hc : stepCost p w q ≤ (a*d)^2 / 16) :
    short (fun s => travel (selected p w hw) (cs s)) R := by
  apply short_of_small_loss _ (marginal_nonneg hw) h1 hR
  intro s
  exact (travel_of_small_step hw hq h1 ha hd had hmin hc (cs s)).trans (hcs s)

/-- Only the geometric no-core premise remains. -/
theorem stepCost_of_no_core (p : U → Y → X) {w : U → Y → ℝ} {q : U → ℝ}
    (hw : ∀ u y, 0 ≤ w u y) (hq : ∀ u, 0 < q u) (h1 : ∑ y, marginal w y = 1)
    {R : ℕ} (hR : 2^R * Fintype.card Y < 3^R)
    (cs : Bool → List (U × U)) {a d : ℝ} (ha : 0 < a)
    (hd : 0 < d) (had : a*d ≤ 4) (hmin : ∀ u, a ≤ q u)
    (hcs : ∀ s, 2*(cs s).length*d ≤ 1/10)
    (hno : ¬ short (fun s => travel (selected p w hw) (cs s)) R) :
    (a*d)^2 / 16 < stepCost p w q :=
  lt_of_not_ge fun hc =>
    hno (core_of_small_step p hw hq h1 hR cs ha hd had hmin hcs hc)

end AnalyticOverlaps.Guard
