import CutOverlaps.PrefixEntropy

noncomputable section

/-! Include the scale in the marker, so the construction
also makes sense in dimension zero. -/

open MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Dictionary
open Transfer

structure RatioMark (K : Type*) [Fintype K] where
  act : AddMonoid.End (Space K)
  ratio : ℝ
  pos : 0 < ratio
  small : ratio ≤ 1
  metric : ∀ x y, dist (act x) (act y) = ratio * dist x y

namespace RatioMark

variable {K : Type*} [Fintype K]

theorem ext {a b : RatioMark K} (f : a.act = b.act) (r : a.ratio = b.ratio) : a = b := by
  cases a
  cases b
  congr

instance : One (RatioMark K) where
  one := ⟨1,1,zero_lt_one,le_rfl,fun _ _ => (one_mul _).symm⟩

instance : Mul (RatioMark K) where
  mul a b := ⟨a.act*b.act,a.ratio*b.ratio,mul_pos a.pos b.pos,
    mul_le_one₀ a.small b.pos.le b.small,fun x y => by
      change dist (a.act (b.act x)) (a.act (b.act y)) = _
      rw [a.metric,b.metric,mul_assoc]⟩

instance : Monoid (RatioMark K) where
  mul_assoc a b c := ext (mul_assoc a.act b.act c.act) (mul_assoc a.ratio b.ratio c.ratio)
  one_mul a := ext (one_mul a.act) (one_mul a.ratio)
  mul_one a := ext (mul_one a.act) (mul_one a.ratio)

def level (a : RatioMark K) := ⌈bits a.ratio⌉₊

theorem rounded (a : RatioMark K) :
    1 ≤ (2:ℝ)^a.level*a.ratio ∧ (2:ℝ)^a.level*a.ratio ≤ 2 := by
  have nn := bits_nonneg a.pos.le a.small
  have lo := Nat.le_ceil (bits a.ratio)
  have hi := Nat.ceil_lt_add_one nn
  have d : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold bits at lo hi
  have l := (div_le_iff₀ d).mp lo
  have h := mul_le_mul_of_nonneg_right hi.le d.le
  rw [add_mul,div_mul_cancel₀ _ d.ne'] at h
  have po : 0 < (2:ℝ)^a.level*a.ratio := mul_pos (by positivity) a.pos
  rw [←Real.log_le_log_iff zero_lt_one po,←Real.log_le_log_iff po (by norm_num),
    Real.log_one,Real.log_mul (by positivity) a.pos.ne',Real.log_pow]
  unfold level
  unfold bits
  constructor <;> linarith only [l,h]

theorem level_eq (a : RatioMark K) : (a.level:ℤ) = ⌈bits a.ratio⌉ :=
  Int.natCast_ceil_eq_ceil (bits_nonneg a.pos.le a.small)

end RatioMark
end CutOverlaps.Dictionary

/-! Prefix products keep both the exact linear action
and the logarithmic clock of the original letters. -/

open MobiusOverlaps.Cuts Finset
namespace CutOverlaps.Dictionary.RatioMark
open Transfer Lags

variable {A K : Type*} [Fintype K] (s : A → RatioMark K)

def linear (a : A) := (s a).act
def timeOf (a : A) := bits (s a).ratio

theorem act_word (n : ℕ) (x : Path A) :
    (multiply s n x).act = multiply (linear s) n x := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (· * (s (x n)).act) ih

theorem ratio_word (n : ℕ) (x : Path A) :
    (multiply s n x).ratio = ∏ j ∈ range n, (s (x j)).ratio := by
  induction n with
  | zero => simp only [range_zero,prod_empty]; rfl
  | succ n ih =>
    rw [prod_range_succ]
    exact congrArg (· * (s (x n)).ratio) ih

theorem cost_word (n : ℕ) (x : Path A) :
    bits (multiply s n x).ratio = time (timeOf s) x n := by
  induction n with
  | zero => simp only [time,range_zero,sum_empty]; change bits 1 = 0; simp [bits]
  | succ n ih =>
    have e : bits (multiply s (n+1) x).ratio =
        bits (multiply s n x).ratio + bits (s (x n)).ratio := by
      change bits ((multiply s n x).ratio * (s (x n)).ratio) = _
      simp only [bits,Real.log_mul (multiply s n x).pos.ne' (s (x n)).pos.ne']
      ring
    rw [e,ih,time,time,sum_range_succ]
    rfl

theorem stamp (n : ℕ) (x : Path A) :
    ((multiply s n x).level:ℤ) = tick (timeOf s) x n := by
  rw [level_eq,cost_word]
  rfl

theorem positive (contract : ∀ a, (s a).ratio < 1) (a : A) : 0 < timeOf s a :=
  div_pos (neg_pos.mpr (Real.log_neg (s a).pos (contract a))) (Real.log_pos (by norm_num))

def maps (r : A → ℝ) (U : A → Module.End ℝ (Space K)) (pos : ∀ a, 0 < r a)
    (contract : ∀ a, r a < 1) (iso : ∀ a x, ‖U a x‖ = ‖x‖) (a : A) : RatioMark K where
  act := Similarity.parts r U a
  ratio := r a
  pos := pos a
  small := (contract a).le
  metric x y := by
    rw [dist_eq_norm,dist_eq_norm,← map_sub]
    change ‖r a • U a (x-y)‖ = _
    rw [norm_smul,Real.norm_of_nonneg (pos a).le,iso]

end CutOverlaps.Dictionary.RatioMark
