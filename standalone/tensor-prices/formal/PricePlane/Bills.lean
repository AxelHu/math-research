module

public import PricePlane.Payload

/-!
# Exact gross costs at one node

A table at power n records n times the per-copy entry, plus one
path-dependent shift. The formulas use the actual cardinalities of
the three exterior layers. The EPR credit and normalization costs are
accounted for separately.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Plane

open Real Fintype

variable {I : Type*}

def gross (n : ℕ) (T : Table I) (a : ℝ) : Table I := fun x => n*T x + a

namespace Geometry
variable (G : Geometry I) (n : ℕ)

def width (i : I) (j : ℕ) := log (card (Layer (G.Letter n i) j))
def credit (i : I) (k : ℕ) := G.l i * G.width n i (k+1)
def normalize (lam : ℝ) (i : I) := lam * log (card (G.Letter n i))

def travel (i : I) (k : ℕ) (b : Bool) (t : ℝ) :=
  if b then t * G.l i * G.width n i k + (1-t) * G.l i * G.width n i (k+1)
  else t * G.l i * G.width n i (k+1) + (1-t) * G.l i * G.width n i (k+2)

theorem width_eq (i : I) (j : ℕ) :
    G.width n i j = log ((G.d i ^ n).choose j) := by
  unfold width Letter
  rw [layer_card,card_fin]

theorem normalize_eq (lam : ℝ) (i : I) : G.normalize n lam i = n * G.fee lam i := by
  unfold normalize Letter fee
  rw [card_fin,Nat.cast_pow,log_pow]
  ring

variable {n} (hn : 0 < n)
include hn

theorem upper_travel (i : I) (k : ℕ) (t : ℝ) :
    G.travel n i k false t =
      n*((1-t) * G.high n i k) + G.credit n i k := by
  simp only [travel,Bool.false_eq_true,ite_false,high,credit,rise,width_eq]
  rw [← mul_div_assoc, mul_div_cancel₀ _ (by positivity : (0 : ℝ) < n).ne']
  ring

theorem lower_travel (i : I) (k : ℕ) (t : ℝ) :
    G.travel n i k true t =
      n*(t * G.low n i k) + G.credit n i k := by
  simp only [travel,ite_true,low,credit,rise,width_eq]
  rw [← mul_div_assoc,mul_div_cancel₀ _ (by positivity : (0 : ℝ) < n).ne']
  ring

variable [DecidableEq I]

/-- Price of either retained summand. On its active slice choose the
better of the two ways to produce it. Both candidates already include
the full price of the new auxiliary pair. -/
def forkBill (lam : ℝ) (i : I) (k : ℕ) (b : Bool) (T : Table I) (x : Corner I) :=
  (if x i = b then min (T x + G.credit n i k)
      (T (Function.update x i (!b)) + G.travel n i k b (if b then 1 else 0))
    else T x + G.credit n i k) + G.normalize n lam i

theorem fork_eq (lam : ℝ) (i : I) (k : ℕ) (b : Bool) (T : Table I) (a : ℝ) :
    G.forkBill (n := n) lam i k b (gross n T a) =
      gross n (G.routed n i k b T) (a + G.normalize n lam i + G.credit n i k) := by
  funext x
  unfold forkBill gross routed
  split
  · rw [mul_min_of_nonneg _ _ (Nat.cast_nonneg n),← min_add_add_right,← min_add_add_right]
    apply congrArg₂ min
    · ring
    · cases b
      · rw [G.upper_travel hn]
        simp
        ring
      · rw [G.lower_travel hn]
        simp
        ring
  · ring

/-- Price of recombining at an interior station. -/
def blendBill (lam merge : ℝ) (t : I → ℝ) (i : I) (k : ℕ) (T : Table I) (x : Corner I) :=
  max (T (Function.update x i true) + G.travel n i k false (t i))
      (T (Function.update x i false) + G.travel n i k true (t i)) +
      G.normalize n lam i + merge - G.credit n i k

theorem blend_eq (lam merge : ℝ) (t : I → ℝ) (i : I) (k : ℕ) (T : Table I)
    (a : ℝ) (x : Corner I) :
    G.blendBill (n := n) lam merge t i k (gross n T a) x =
      n * G.interior n t i k T x + (a + G.normalize n lam i + merge) := by
  rw [blendBill,G.upper_travel hn,G.lower_travel hn,interior,
    mul_max_of_nonneg _ _ (Nat.cast_nonneg n)]
  unfold gross
  simp only [sub_eq_add_neg,← max_add_add_right]
  apply congrArg₂ max <;> ring

end Geometry
end PhasePrices.Plane
