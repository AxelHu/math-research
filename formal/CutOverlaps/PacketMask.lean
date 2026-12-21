import CutOverlaps.PacketLiteral

/-! At future depths the masked conditional variance is exactly the
original reference variance of the old indices, even on overlapping
cell labels. The activation input becomes a conditional probability. -/

noncomputable section
open Finset
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.Packet

open MeasureTheory Transfer
variable {E L K : Type*} [Fintype K] {m : ℕ} (p : Fin m → Law E)
    (f : Fin m → E → L) (Y : Fin m → E → Space K) (θ : K → Fin 3)
    (S : Finset (Fin m))

def useOld (i : Fin m) := if i ∈ S then Y i else fun _ => (0 : Space K)

def traceAt (n : ℕ) (z : Samples p) :=
  ∑ i ∈ S, Reference.variance (p i) (f i) (Y i) (Reference.grid θ) n
    ((p i).value (z i))

def eventAt (n : ℕ) (η : ℝ) := {z | η ≤ traceAt p f Y θ S n z}

theorem trace_rows {t n : ℕ} (h : t ≤ n) (x : Samples p)
    (y : Samples (rows p (tags f Y θ t) x)) :
    totalVariance (rows p (tags f Y θ t) x) (tags f (useOld Y S) θ n) (useOld Y S) n y =
      traceAt p f Y θ S n (original p (tags f Y θ t) x y) := by
  let D := tags f Y θ t
  let a := rows p D x
  let w (i : Fin m) := variance (a i) (tags f (useOld Y S) θ n i) (y i) (useOld Y S i) n
  calc
    _ = ∑ i ∈ S, w i := by
      refine (sum_subset (subset_univ _) ?_).symm
      intro i _ hi
      simp only [useOld,if_neg hi]
      exact zero_variance _ _ _ _
    _ = _ := by
      refine sum_congr rfl fun i hi => ?_
      have e : useOld Y S i = Y i := if_pos hi
      rw [show w i = variance (a i) (Reference.label (f i) (useOld Y S i)
        (Reference.grid θ) n) (y i) (useOld Y S i) n from rfl,e]
      exact restrict_variance (p i) (D i) (x i) (nested (f i) (Y i) θ h) (Y i) (y i) n

theorem rate_rows {t n : ℕ} (h : t ≤ n) (x : Samples p) (η : ℝ) :
    oldRate (rows p (tags f Y θ t) x) f (useOld Y S) θ n η =
      (Narrow.copies p).real (cells p (tags f Y θ t) x ∩ eventAt p f Y θ S n η) /
        (Narrow.copies p).real (cells p (tags f Y θ t) x) := by
  rw [←local_mass (rows_law p _ x) (rows_live p _ x)]
  unfold oldRate
  congr 1
  ext y
  exact (congrArg (fun a => η ≤ a) (trace_rows p f Y θ S h x y)).to_iff

end CutOverlaps.Dictionary.Packet
