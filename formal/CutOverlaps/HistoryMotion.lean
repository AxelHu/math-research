import CutOverlaps.HistoryScale

/-! Backward propagation costs at most P per letter. At a selected
slot starting v letters after a target the common intervening word
has length at most 2v. Absorb the entire exponential propagation loss
at the incoming clock, using v ≥ 1. -/
noncomputable section
open Set MobiusOverlaps.Cuts HolomorphicOverlaps HolomorphicOverlaps.History
  AnalyticOverlaps.Guard
open scoped Classical
namespace CutOverlaps.History
open Components Slots

variable {N K D J d b P u v : ℕ} {B B₀ η : ℝ}

structure Base (K P : ℕ) (η B : ℝ) : Prop where
  one : 1 ≤ B
  grows : (P:ℝ)^2 ≤ B
  first : (P:ℝ)^2 * 4 * (2*K) ≤ η * B

theorem choose_base (K P : ℕ) (hη : 0 < η) (B₀ : ℝ) :
    ∃ B ≥ B₀, Base K P η B := by
  let c : ℝ := (P:ℝ)^2 * 4 * (2*K)
  let B := max (max 1 B₀) (max ((P:ℝ)^2) (c/η))
  have l : max 1 B₀ ≤ B := le_max_left _ _
  have r : max ((P:ℝ)^2) (c/η) ≤ B := le_max_right _ _
  refine ⟨B,(le_max_right _ _).trans l,(le_max_left _ _).trans l,
    (le_max_left _ _).trans r,?_⟩
  rw [mul_comm η]
  exact (div_le_iff₀ hη).mp ((le_max_right _ _).trans r)

theorem Base.later (a : Base K P η B) (hp : 0 < P) (hv : 1 ≤ v) (hu : u ≤ 2*v) :
    (P:ℝ)^u * 4 * (2*K) ≤ η * B^v := by
  have h : (1:ℝ) ≤ P := by exact_mod_cast hp
  cases v with
  | zero => omega
  | succ v =>
    calc
      _ ≤ (P:ℝ)^(2*(v+1)) * 4 * (2*K) := by gcongr; exact h
      _ = ((P:ℝ)^2 * 4 * (2*K)) * ((P:ℝ)^2)^v := by rw [pow_mul,pow_succ]; ring
      _ ≤ (η*B)*B^v := mul_le_mul a.first (pow_le_pow_left₀ (sq_nonneg _) a.grows _)
        (by positivity) ((by positivity : 0 ≤ (P:ℝ)^2 * 4 * (2*K)).trans a.first)
      _ = _ := by rw [pow_succ]; ring

def demand (B : ℝ) (d N : ℕ) := ⌈3 * B^d * magnitude N^3⌉₊

theorem demand_pos (hB : 1 ≤ B) (d N : ℕ) : 0 < demand B d N := by
  have hb := zero_lt_one.trans_le hB
  unfold demand magnitude
  positivity

theorem demand_upper (hB : 1 ≤ B) (d N : ℕ) :
    (demand B d N : ℝ) ≤ 4 * B^d * magnitude N^3 := by
  have hb := zero_lt_one.trans_le hB
  have hu : 1 ≤ B^d * magnitude N^3 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hB) (one_le_pow₀ (one_le_pow₀ (by norm_num)))
  refine (Nat.ceil_lt_add_one (by unfold magnitude; positivity)).le.trans ?_
  linarith only [hu]

theorem Ample.demand_lower (a : Ample K D J N) (hJ : 0 < J) (hK : 0 < K)
    (hB : 1 ≤ B) (hd : d ≤ N) :
    ((D*d:ℕ):ℝ) + 2 * B^d * magnitude N^3 ≤ demand B d N := by
  rw [Nat.cast_mul]
  refine le_trans ?_ (Nat.le_ceil _)
  linarith only [a.prefix_cost hJ hK hB hd]

theorem Base.motion_budget (a : Base K P η B) (hK : 0 < K) (hp : 0 < P)
    (hd : d < b) (hu : u ≤ 2*(b-d)) (N : ℕ) :
    ((P^u * demand B d N : ℕ) : ℝ) ≤ η*(B^b * budget K N) := by
  have bound := a.later hp (show 1 ≤ b-d by omega) hu
  have hb := zero_lt_one.trans_le a.one
  have ht := budget_pos hK N
  rw [Nat.cast_mul,Nat.cast_pow]
  calc
    _ ≤ (P:ℝ)^u * (4*B^d * magnitude N^3) :=
      mul_le_mul_of_nonneg_left (demand_upper a.one d N) (by positivity)
    _ = ((P:ℝ)^u*4*(2*K)) * (B^d*budget K N) := by rw [← budget_eq hK N]; ring
    _ ≤ (η * B^(b-d)) * (B^d * budget K N) := mul_le_mul_of_nonneg_right bound (by positivity)
    _ = η * (B^(b-d+d) * budget K N) := by rw [pow_add]; ring
    _ = _ := by rw [Nat.sub_add_cancel hd.le]

end CutOverlaps.History
