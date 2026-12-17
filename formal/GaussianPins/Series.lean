import Mathlib.Analysis.Real.OfDigits
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# Coding and separation in the complex plane

An inverse complex base is the single linear part. No open set hypothesis
is hidden in the dimension calculation: we certify a first-letter gap.
-/
noncomputable section
open Complex Set
namespace GaussianPins

structure System (m : ℕ) where
  b : ℂ
  N : ℝ
  digit : Fin m → ℂ
  C : ℝ
  hN : 1 < N
  hb : ‖b‖ = N
  hC : 0 ≤ C
  bd : ∀ a, ‖digit a‖ ≤ C

namespace System
variable {m : ℕ} (S : System m)

lemma pos : 0 < S.N := lt_trans zero_lt_one S.hN
lemma b_ne : S.b ≠ 0 := norm_pos_iff.mp (S.hb.symm ▸ S.pos : 0 < ‖S.b‖)
lemma small : S.N⁻¹ < 1 := inv_lt_one_of_one_lt₀ S.hN

/-- Coding starts at digit zero. -/
def code (x : ℕ → Fin m) : ℂ := ∑' j : ℕ, S.b⁻¹ ^ j * S.digit (x j)
def attractor : Set ℂ := range S.code
def step (a : Fin m) (z : ℂ) : ℂ := S.digit a + S.b⁻¹ * z

lemma major : Summable fun j : ℕ => S.N⁻¹ ^ j * S.C :=
  (summable_geometric_of_lt_one (inv_nonneg.mpr S.pos.le) S.small).mul_right _

lemma major_bound (x : ℕ → Fin m) (j : ℕ) :
    ‖S.b⁻¹ ^ j * S.digit (x j)‖ ≤ S.N⁻¹ ^ j * S.C := by
  rw [norm_mul, norm_pow, norm_inv, S.hb]
  exact mul_le_mul_of_nonneg_left (S.bd _) (pow_nonneg (inv_nonneg.mpr S.pos.le) _)

lemma summable (x : ℕ → Fin m) :
    Summable fun j : ℕ => S.b⁻¹ ^ j * S.digit (x j) :=
  S.major.of_norm_bounded (S.major_bound x)

theorem code_continuous : Continuous S.code := by
  refine continuous_tsum (f := fun j (x : ℕ → Fin m) => S.b⁻¹ ^ j * S.digit (x j))
    (fun j => continuous_const.mul
      ((continuous_of_discreteTopology : Continuous S.digit).comp (continuous_apply j)))
    S.major (fun j x => S.major_bound x j)

theorem compact : IsCompact S.attractor := isCompact_range S.code_continuous

theorem shift (x : ℕ → Fin m) :
    S.code x = S.step (x 0) (S.code fun n => x (n+1)) := by
  unfold code step
  rw [(S.summable x).tsum_eq_zero_add, pow_zero, one_mul, ← tsum_mul_left]
  congr 1
  exact tsum_congr fun n => by rw [pow_succ', mul_assoc]

theorem self_similar : S.attractor = ⋃ a : Fin m, S.step a '' S.attractor := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    exact mem_iUnion.mpr ⟨x 0, _, ⟨fun n => x (n+1), rfl⟩, (S.shift x).symm⟩
  · intro hz
    obtain ⟨a, _, ⟨x,rfl⟩,rfl⟩ := mem_iUnion.mp hz
    exact ⟨fun n => Nat.casesOn n a x, S.shift _⟩

theorem similarity (a : Fin m) (z w : ℂ) :
    dist (S.step a z) (S.step a w) = S.N⁻¹ * dist z w := by
  rw [step, step, dist_add_left, Complex.dist_eq, ← mul_sub, norm_mul, norm_inv, S.hb,
    Complex.dist_eq]

theorem code_bound (x : ℕ → Fin m) : ‖S.code x‖ ≤ S.C / (1 - S.N⁻¹) := by
  have hs : Summable fun j : ℕ => ‖S.b⁻¹ ^ j * S.digit (x j)‖ :=
    S.major.of_nonneg_of_le (fun _ => norm_nonneg _) (S.major_bound x)
  refine (norm_tsum_le_tsum_norm hs).trans ?_
  refine (hs.tsum_le_tsum (S.major_bound x) S.major).trans_eq ?_
  rw [tsum_mul_right, tsum_geometric_of_lt_one (inv_nonneg.mpr S.pos.le) S.small,
      mul_comm, div_eq_mul_inv]

theorem tail_bound (x : ℕ → Fin m) : ‖S.b⁻¹ * S.code x‖ ≤ S.C / (S.N-1) := by
  rw [norm_mul, norm_inv, S.hb]
  refine (mul_le_mul_of_nonneg_left (S.code_bound x) (inv_nonneg.mpr S.pos.le)).trans_eq ?_
  have h := S.pos.ne'
  have h' := sub_pos.mpr S.hN
  have h'' := sub_pos.mpr S.small
  field_simp


def Spaced (g : ℝ) : Prop := 0 < g ∧ ∀ a b : Fin m, a ≠ b →
    g + 2 * (S.C / (S.N-1)) ≤ dist (S.digit a) (S.digit b)

theorem first_gap {g : ℝ} (h : S.Spaced g) {a b : Fin m} (hne : a ≠ b)
    {x y : ℂ} (hx : x ∈ S.attractor) (hy : y ∈ S.attractor) :
    g ≤ dist (S.step a x) (S.step b y) := by
  obtain ⟨u,rfl⟩ := hx
  obtain ⟨v,rfl⟩ := hy
  have e := dist_triangle (S.digit a) (S.step a (S.code u)) (S.digit b)
  have f := dist_triangle (S.step a (S.code u)) (S.step b (S.code v)) (S.digit b)
  rw [step, dist_self_add_right] at e
  unfold step at f
  rw [dist_comm (_ + S.b⁻¹ * S.code v) (S.digit b), dist_self_add_right] at f
  unfold step at *
  linarith [h.2 a b hne, S.tail_bound u, S.tail_bound v]

theorem disjoint_first {g : ℝ} (h : S.Spaced g) {a b : Fin m} (hne : a ≠ b) :
    Disjoint (S.step a '' S.attractor) (S.step b '' S.attractor) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,eq⟩
  have := S.first_gap h hne hx hy
  rw [eq, dist_self] at this
  exact (not_lt_of_ge this) h.1

end System
end GaussianPins
