import PairedEntropy.Direction
import PairedEntropy.Product

/-! Geometric data suffice on stable accurate paths. The two nonempty alphabets are constructed from the laws. -/

noncomputable section
open Finset SpreadProjections PinnedProfiles Real
open scoped Classical

open scoped RealInnerProductSpace
open Module

namespace PairedEntropy


def packingLog (n : ℕ) (M P N : ℝ) := log (boxCost n M P N)

theorem packingLog_nonneg (n : ℕ) {M P N : ℝ} (hm : 0 ≤ M) (hp : 0 ≤ P) (hn : 0 ≤ N) :
    0 ≤ packingLog n M P N := log_nonneg (box_one n hm hp hn)

theorem packing_eq (n : ℕ) {M P N : ℝ} (hm : 0 ≤ M) (hp : 0 ≤ P) (hn : 0 ≤ N) (b : ℝ) :
    exp (productCost (↑(n+1:ℕ)) b (packingLog n M P N)) = boxCost n M P N * (exp b)^n := by
  rw [productCost,add_comm,exp_add,packingLog,exp_log (zero_lt_one.trans_le (box_one n hm hp hn)),
    Nat.cast_succ,add_sub_cancel_right,exp_nat_mul]

variable {Ω I K : Type*} [Fintype Ω] [Fintype I] [Fintype K]
  {l m J : ℕ} (T : Tilt Ω I J) (A : Plan l m J) (Y : ℕ → ℕ → Ω → K)

def heavyLabels (p : ℝ) (j : ℕ) :=
  selected T.μ (T.cell j) (T.cell (j+1)) (fun y => ¬light T.μ T.cell p j y)

def stableLabels (h : 0 < T.delta) (ε : ℝ) (v : ℕ × ℕ) :=
  selected (T.law h) (Y v.1 v.2) (Y v.1 (v.2+1)) (fun y => ¬T.unstable ε (A.atStep v) y)

def Geometry (h : 0 < T.delta) (noise : Ω → Prop) (ε b : ℝ) (d : ℕ) (M P N : ℝ) :=
  ∀ v ∈ visits l m, ∀ x, 0 < (T.law h).w x → T.stable ε (A.atStep v) x →
    ¬wrong T noise (threshold b d) (A.atStep v) x →
    Nonempty (Vectors (heavyLabels T (threshold b d) (A.atStep v) x)
      (stableLabels T A Y h ε v x) d M P N (exp b))

theorem polar_from_geometry {h : 0 < T.delta} {noise : Ω → Prop} {ε b M P N : ℝ}
    {n : ℕ} (hm : 0 ≤ M) (hp : 0 ≤ P) (hn : 0 ≤ N) (hb : 0 < b)
    (hf : Fanout T.cell J (exp (↑(n+1:ℕ)*b)))
    (hg : Geometry T A Y h noise ε b (n+1) M P N) :
    Polar T A Y h noise ε (threshold b ↑(n+1:ℕ))
      (productCost ↑(n+1:ℕ) b (packingLog n M P N)) := by
  intro v hv j
  have hj := A.bound _ hv
  intro x hx hs hw
  have hst : T.stable ε j x := not_not.mp hs
  obtain ⟨F⟩ := hg v hv x hx hst hw
  have hs' : exp (↑(n+1:ℕ)*b) * threshold b ↑(n+1:ℕ) < 1 := by
    rw [threshold_ok,exp_lt_one_iff]
    linarith only [hb]
  have hX := has_heavy T.μ T.cell hf (exp_pos _).le hs' hj (T.ac h x hx)
  have hY := has_stable _ (Y v.1 v.2) (Y v.1 (v.2+1)) hx hs
  rw [packing_eq n hm hp hn]
  exact vectors_count hX hY hm hp hn (one_le_exp_iff.mpr hb.le) F

end PairedEntropy
