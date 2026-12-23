import CutOverlaps.PlaceSelectLocateDyadic

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Locate
open DistinctPressure DistinctPressure.PacketGain Localization

variable {x y z u : ℂ} {R C a t r : ℝ} {j b v e : ℕ} {f : ℂ → ℂ}

variable {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {q : ℂ}
    [Fintype A] (d : Disks.Ground F K D I V i q)
    {U W H : List A}

local notation "run" => RealMultipliers.word φ

variable {c : Atlas I V} {X : Type*} [Fintype X] [Nonempty X]
    {P R₀ G : ℕ} {s : ℝ}

/-- Fixed overheads are absorbed by a single multiple of the base
length, which is n for the middle and nk for the long row. -/
structure Fixed (d : Disks.Ground F K D I V i q) (c : Atlas I V) (C : ℝ) (n : ℕ) : Prop where
  large : 0 < n
  small : period n ≤ d.h
  margin : period n ≤ period c.J/2
  cap : C ≤ (2:ℝ)^n
  mass : c.centers.card * (2*(c.K:ℝ)) ≤ (2:ℝ)^n
  speed : 48*(c.K:ℝ)*weight d ≤ (2:ℝ)^n

theorem eventually_fixed (c : Atlas I V) (C : ℝ) : ∀ᶠ n : ℕ in atTop, Fixed d c C n := by
  have limit := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)
  filter_upwards [eventually_gt_atTop 0,
    Ball.periods_zero.eventually (gt_mem_nhds d.pos),
    Ball.periods_zero.eventually (gt_mem_nhds (half_pos (period_pos c.J))),
    limit.eventually (eventually_ge_atTop C),
    limit.eventually (eventually_ge_atTop (c.centers.card*(2*(c.K:ℝ)))),
    limit.eventually (eventually_ge_atTop (48*(c.K:ℝ)*weight d))] with n pos small margin cap mass fee
  exact ⟨pos,small.le,margin.le,cap,mass,fee⟩

namespace Fixed
variable {d} (h : Fixed d c C n)
include h

theorem fits (lim : ⌈s⌉₊ ≤ G*n) (short : attr φ H ≤ period (v+(G+1)*n)) :
    Fits (c.K*(2*depth s)) v (size d H) := by
  have top : 24*(↑(c.K*(2*depth s):ℕ):ℝ)*weight d ≤ (2:ℝ)^((G+1)*n) := by
    rw [depth]
    push_cast
    refine le_trans ?_ (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2)
      (show n+⌈s⌉₊ ≤ (G+1)*n by rw [Nat.add_mul,one_mul];omega))
    rw [pow_add]
    exact le_trans (le_of_eq (by ring))
      (mul_le_mul_of_nonneg_right h.speed (show 0 ≤ (2:ℝ)^⌈s⌉₊ by positivity))
  have charge : 24*(↑(c.K*(2*depth s):ℕ):ℝ)*size d H ≤ period v := by
    rw [size,←mul_assoc]
    exact (mul_le_mul top short (norm_nonneg _) (by positivity)).trans (pay (by omega))
  have pos : 0 < c.K*(2*depth s) := Nat.mul_pos c.charge (by rw [depth]; positivity)
  have one : (1:ℝ) ≤ (↑(c.K*(2*depth s):ℕ):ℝ) := by exact_mod_cast pos
  exact ⟨size_pos d _,(mul_le_mul_of_nonneg_right (by linarith only [one])
    (size_pos d H).le).trans charge,charge⟩

theorem paid (lim : ⌈s⌉₊ ≤ G*n) (card : (Fintype.card X:ℝ) ≤ (2:ℝ)^(P*n)) :
    (expense c (2*depth s) X:ℝ) * period ((3*P+G+1)*n) ≤ 1/(Fintype.card X:ℝ) := by
  have cap : (↑(c.centers.card*(c.K*(2*depth s)):ℕ):ℝ) ≤ (2:ℝ)^((G+1)*n) := by
    rw [depth]
    push_cast
    refine le_trans ?_ (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2)
      (show n+⌈s⌉₊ ≤ (G+1)*n by rw [Nat.add_mul,one_mul];omega))
    rw [pow_add]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h.mass (show 0 ≤ (2:ℝ)^⌈s⌉₊ by positivity))
    exact le_of_eq (by ring)
  rw [le_div_iff₀ (by positivity),expense,Nat.cast_mul,Nat.cast_pow]
  have pos := period_pos ((3*P+G+1)*n)
  refine (mul_le_mul (mul_le_mul_of_nonneg_right
    (mul_le_mul (pow_le_pow_left₀ (by positivity) card 2) cap (by positivity) (by positivity))
    pos.le) card (by positivity) (by positivity)).trans ?_
  rw [mul_right_comm,←pow_mul,←pow_add,←pow_add,
    show P*n*2+(G+1)*n+P*n = (3*P+G+1)*n by ring,multiply]

end Fixed
end Locate

end CutOverlaps.History.Sets
