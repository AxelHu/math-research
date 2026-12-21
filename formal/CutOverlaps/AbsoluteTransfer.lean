import CutOverlaps.AbsoluteClock

noncomputable section

/-! On a fixed multiplier and cell history each
charged displacement has precisely the one-coordinate
reference law. Its conditional mean is paid by the
corresponding variance at that level. -/

open MeasureTheory Finset
open scoped Classical
namespace CutOverlaps.Dictionary.Frames

variable {E L K : Type*} [Fintype K] {m : ℕ}
    (w : Frames E L K m) (p : Fin m → Law E) (θ : K → Fin 3)

theorem bounds (k : ℕ) (i : Fin m) (x : Samples p) :
    0 ≤ w.change p θ k i x ∧ w.change p θ k i x ≤ (Fintype.card K:ℝ) := by
  rw [change]
  split
  · have h := Reference.bound (p i) (w.mark i) (w.field p x i) (Reference.grid θ) k (x i)
    rw [Reference.dimension] at h
    exact h
  exact ⟨le_rfl,by positivity⟩

theorem observed (k : ℕ) (x : Samples p) :
    Predict.localRead p ((w.history p θ k).atPoint x) (w.change p θ k) := by
  intro i y hy z hz e
  simp only [change,active,field,w.same p θ hy,w.same p θ hz,Rectangle.value,e]

theorem mean (k : ℕ) (x : Samples p) (i : Fin m) :
    Predict.mean (Narrow.copies p) ((w.history p θ k).atPoint x) (w.change p θ k i) ≤
      w.rate p θ k i x := by
  by_cases h : w.active p k i x
  · let Y := w.field p x i
    let f (z : E) := Reference.motion (p i) (w.mark i) Y (Reference.grid θ) z k
    have eq (y) (hy : y ∈ (w.history p θ k).atPoint x) :
        w.change p θ k i y = f (Rectangle.value p i y) := by
      have same := w.same p θ hy
      have act : w.active p k i y := by simpa only [active,same] using h
      rw [change,if_pos act]
      simp only [f,Y,field,same]
    rw [w.shape] at eq ⊢
    rw [Rectangle.by_value p _ i x f _ eq,rate,if_pos h]
    exact Reference.conditional (p i) (w.mark i) Y (Reference.grid θ) k (x i)
  have e : Set.EqOn (w.change p θ k i) (fun _ => 0) ((w.history p θ k).atPoint x) := by
    intro y hy
    have same := w.same p θ hy
    have act : ¬w.active p k i y := by simpa only [active,same] using h
    exact if_neg act
  rw [Predict.mean,setIntegral_congr_fun ((w.history p θ k).meas _) e,integral_zero,zero_div,
    rate,if_neg h]

def boxes (η : ℝ) (n : ℕ) :
    Predict.Boxes p (w.change p θ) (w.gate p θ η) (Fintype.card K) η n where
  past := w.history p θ
  range k _ := w.bounds p θ k
  fixed _ _ _ _ h := w.gate_eq p θ η h
  visible _ _ _ _ h := w.visible p θ η h
  shape k _ x _ := by
    rw [w.shape]
    exact Rectangle.shape p _ x
  localRead k _ x _ := w.observed p θ k x
  low k _ x hx := (sum_le_sum fun i _ => w.mean p θ k x i).trans
    (le_of_lt (show ∑ i, w.rate p θ k i x < η from hx))

end CutOverlaps.Dictionary.Frames

/-! The actual finite spelling law may have arbitrary
dependencies. Only the separate marginals enter the
reference and the exact excess entropy. -/

open MeasureTheory Finset Real
open scoped Classical
namespace CutOverlaps.Dictionary.Frames

variable {E L K : Type*} [Fintype K] {m : ℕ}
    (w : Frames E L K m) (p : Fin m → Law E) (θ : K → Fin 3)
    (P : Measure (Samples p)) [IsProbabilityMeasure P]

def separate := ∑ i, price (p i).mass id

def excess := log 2 * (separate p - price P id)

def amount (K : Type*) [Fintype K] (η : ℝ) (n : ℕ) :=
  (exp 1-1)*(n:ℝ)*η + (Fintype.card K:ℝ)*excess p P

theorem gated (law : Predict.marginals p P) {η : ℝ} (hn : 0 ≤ η) (n : ℕ) :
    (∫ x, Predict.carry (w.change p θ) (w.gate p θ η) n x ∂P) ≤ amount p P K η n := by
  rcases (Nat.zero_le (Fintype.card K)).eq_or_lt with e|d
  · have eq (k : ℕ) (i : Fin m) (x : Samples p) : w.change p θ k i x = 0 := by
      have h := w.bounds p θ k i x
      rw [←e,Nat.cast_zero] at h
      exact le_antisymm h.2 h.1
    simp only [Predict.carry,Predict.paid,eq,sum_const_zero,ite_self,integral_zero,
      amount,←e,Nat.cast_zero,zero_mul,add_zero]
    exact mul_nonneg (mul_nonneg Predict.slope_nn (by positivity)) hn
  exact (w.boxes p θ η n).bound (by exact_mod_cast d) hn law

theorem ungated (law : Predict.marginals p P) (i : Fin m) :
    (∫ x, bits ((p i).weight (x i)) ∂P) = price (p i).mass id :=
  Predict.one_coordinate p P law i

end CutOverlaps.Dictionary.Frames
