import CutOverlaps.ReferencePath

noncomputable section

/-! Within each reference cell the one-step
displacement between successive conditional means has
conditional second moment bounded by the covariance
trace. Everything is expressed on actual weights. -/

open Finset
open scoped Classical
namespace CutOverlaps.Dictionary.Reference
open Transfer

variable {E L J V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (p : Law E) (M : E → L) (Y : E → V) (a : Dyadic V J)

def variance (k : ℕ) (x : E) := Cell.average p (label M Y a k)
  (fun z => ((2:ℝ)^k * dist (point p M Y a k x) (Y z))^2) x

theorem constant (k : ℕ) (x y : E) (eq : label M Y a k x = label M Y a k y) :
    variance p M Y a k x = variance p M Y a k y := by
  unfold variance
  rw [known p M Y a k x y eq]
  exact Cell.fixed p _ eq _

theorem bound (k : ℕ) (i : Fin p.size) :
    0 ≤ motion p M Y a (p.value i) k ∧ motion p M Y a (p.value i) k ≤ a.D^2 := by
  refine ⟨sq_nonneg _,pow_le_pow_left₀ (mul_nonneg (by positivity) dist_nonneg) ?_ 2⟩
  let u := point p M Y a k (p.value i)
  refine (mul_le_mul_of_nonneg_left (Cell.distance p (label M Y a (k+1)) Y u i)
    (by positivity : 0 ≤ (2:ℝ)^k)).trans ?_
  rw [←Transfer.average_mul]
  refine (Cell.compare p _ i _ (fun _ => a.D) ?_).trans_eq (Cell.constant p _ i a.D)
  intro j eq
  rw [dist_comm]
  exact from_parent p M Y a k i _ (finer M Y a k _ _ eq)

theorem inside (k : ℕ) (i j : Fin p.size)
    (eq : label M Y a k (p.value j) = label M Y a k (p.value i)) :
    motion p M Y a (p.value j) k ≤ Cell.average p (label M Y a (k+1))
      (fun z => ((2:ℝ)^k * dist (point p M Y a k (p.value i)) (Y z))^2) (p.value j) := by
  simp only [motion,jump,path,known p M Y a k _ _ eq,mul_pow]
  rw [Transfer.average_mul]
  exact mul_le_mul_of_nonneg_left
    (Cell.distance_square p _ Y _ j) (sq_nonneg _)

theorem conditional (k : ℕ) (i : Fin p.size) :
    Cell.average p (label M Y a k) (fun x => motion p M Y a x k) (p.value i) ≤
      variance p M Y a k (p.value i) := by
  unfold variance
  conv_rhs => rw [←Cell.condition p _ (label M Y a (k+1)) _ (finer M Y a k)]
  exact Cell.compare p _ i _ _ (inside p M Y a k i)

end CutOverlaps.Dictionary.Reference

/-! A single family of actual reference means on
all absolute cells. The multiplier is fixed here. -/

open Finset
namespace CutOverlaps.Dictionary.Reference
open Transfer

variable {E L K : Type*} [Fintype K] (p : Law E)
    (M : E → L) (Y : E → Space K)

def grid (θ : K → Fin 3) := (Dyadic.euclidean K).three θ

def reader (l : L) : Readers K where
  value θ k y := Cell.read p (label M Y (grid θ) k) Y (l,(grid θ).cell k y)
  fixed := by
    intro θ k x y eq
    exact congrArg (fun j => Cell.read p (label M Y (grid θ) k) Y (l,j)) eq

theorem actual (x : E) (θ : K → Fin 3) (k : ℕ) :
    (reader p M Y (M x)).value θ k (Y x) = point p M Y (grid θ) k x :=
  Cell.reading p _ _ x

theorem account (x : E) (k : ℕ) :
    (reader p M Y (M x)).motion (Y x) k = ∑ θ, motion p M Y (grid θ) x k := by
  simp only [Readers.motion,jump,Readers.track,actual,motion,path]

theorem dimension (θ : K → Fin 3) : (grid θ).D ^ 2 = (Fintype.card K:ℝ) :=
  Real.sq_sqrt (by positivity)

theorem allowance (i : Fin p.size) (S : Finset ℕ) :
    ∑ k ∈ S, (reader p M Y (M (p.value i))).motion (Y (p.value i)) k ≤
      (Fintype.card (K → Fin 3):ℝ) * (5*Fintype.card K*price p M Y (p.value i)) := by
  simp_rw [account]
  rw [sum_comm]
  refine (sum_le_sum fun θ _ => energy p M Y (grid θ) i S).trans_eq ?_
  simp only [dimension,sum_const,card_univ,nsmul_eq_mul]

end CutOverlaps.Dictionary.Reference

/-! True endpoints are recovered as soon as the finite
list of possible translations in the fixed multiplier
class is separated at the stated terminal scale. -/

open Filter Finset
namespace CutOverlaps.Dictionary.Reference
open Transfer

variable {E L K : Type*} [Fintype K] (p : Law E)
    (M : E → L) (Y : E → Space K)

def resolved (T : ℕ) :=
  ∀ i j, M (p.value i) = M (p.value j) →
    Y (p.value i) = Y (p.value j) ∨
      max (extent K) (1/4) < (2:ℝ)^T * dist (Y (p.value i)) (Y (p.value j))

theorem eventually_resolved : ∀ᶠ T in atTop, resolved p M Y T := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases eq : Y (p.value i) = Y (p.value j)
  · exact Eventually.of_forall fun _ _ => Or.inl eq
  have d := dist_pos.mpr eq
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).eventually
    (eventually_gt_atTop (max (extent K) (1/4) / dist (Y (p.value i)) (Y (p.value j))))] with T h
  exact fun _ => Or.inr ((div_lt_iff₀ d).mp h)

theorem recover {T : ℕ} (ready : resolved p M Y T) (i : Fin p.size) (θ : K → Fin 3) :
    (reader p M Y (M (p.value i))).value θ T (Y (p.value i)) = Y (p.value i) := by
  rw [actual,eq_comm,←dist_eq_zero]
  let f := label M Y (grid θ) T
  refine le_antisymm ((Cell.distance p f Y (Y (p.value i)) i).trans ?_) dist_nonneg
  refine (Cell.compare p f i _ (fun _ => 0) ?_).trans_eq (Cell.constant p _ i _)
  intro j eq
  rcases ready i j (congrArg Prod.fst eq.symm) with same|sep
  · rw [same,dist_self]
  have h := small M Y (grid θ) T _ _ eq.symm
  exact (sep.not_ge (h.trans (le_max_left _ _))).elim

end CutOverlaps.Dictionary.Reference
