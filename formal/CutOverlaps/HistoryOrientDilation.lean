import CutOverlaps.HistoryOrientLinear
import CutOverlaps.HistoryPlaneArea

/-! Select powers of the distinguished letter at all dyadic shifts.
A fixed additional iterate puts every input in the desired neighborhood. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory
open scoped Classical
namespace CutOverlaps.History.Oriented
open Cells Phase Components GroupGain Sets

variable {A : Type*} [Fintype A] {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {D : ℝ} {i : A} {r : ℂ}
  {F : RealMultipliers.OpenFamily Ω φ} {g : Disks.Ground F K D I V i r}
  {L : Bool → List A} {T : ℕ → Bool → List A} {q : Pack A} {J N m : ℕ}

open RealMultipliers (word_append)
local notation "W" => RealMultipliers.word φ
variable {z w : ℂ} {x y a h ε : ℝ}

theorem crossing (pos : 0 < x) (small : x < 1) (j : ℕ) :
    ∃ n : ℕ, x*period j ≤ x^n ∧ x^n ≤ period j := by
  have h := exists_pow_lt_of_lt_one (period_pos j) small
  refine ⟨Nat.find h,?_,(Nat.find_spec h).le⟩
  cases e : Nat.find h with
  | zero =>
    rw [pow_zero]
    exact mul_le_one₀ small.le (period_pos _).le (Jet.unit _)
  | succ n =>
    have pre := not_lt.mp (Nat.find_min h (show n < Nat.find h by omega))
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left pre pos.le

theorem shifts (g : Disks.Ground F K D I V i r) (pe : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ ∃ k : ℕ → ℕ, ∀ j,
      a*period j ≤ ‖r^(k j)‖ ∧ ‖r^(k j)‖ ≤ period j ∧
      ∀ m ≥ k j, ∀ z ∈ K, r^m*z ∈ ball (0:ℂ) ε := by
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one
    (div_pos pe (zero_lt_one.trans_le g.one)) g.base.small
  choose t ht using crossing g.base.pos g.base.small
  refine ⟨‖r‖^n*‖r‖,mul_pos (pow_pos g.base.pos _) g.base.pos,fun j => n+t j,fun j => ?_⟩
  rw [norm_pow,pow_add,mul_assoc]
  refine ⟨mul_le_mul_of_nonneg_left (ht j).1 (pow_nonneg g.base.pos.le _),
    (mul_le_of_le_one_left (pow_nonneg g.base.pos.le _)
      (pow_le_one₀ g.base.pos.le g.base.small.le)).trans (ht j).2,?_⟩
  intro m hm z hz
  rw [mem_ball,dist_zero_right,norm_mul,norm_pow]
  have ok := pow_le_pow_of_le_one g.base.pos.le g.base.small.le
    ((Nat.le_add_right n (t j)).trans hm)
  exact lt_of_le_of_lt (mul_le_mul ok (g.bound _ (g.base.core.sub hz))
    (norm_nonneg _) (pow_nonneg g.base.pos.le _))
    ((lt_div_iff₀ (zero_lt_one.trans_le g.one)).mp hn)

theorem dilation (g : Disks.Ground F K D I V i r) (m : ℕ) (hz : z ∈ K) :
    r^m*z ∈ K := by
  rw [← g.anchor m (g.base.core.sub hz)]
  exact invariant_word g.base.core.forward _ hz

theorem stretch (u z w : ℂ) : dist (u*z) (u*w) = ‖u‖ * dist z w := by
  rw [dist_eq_norm,← mul_sub,norm_mul,← dist_eq_norm]

theorem shrink (j : ℕ) (z w : ℂ) :
    dist ((period j:ℂ)*z) ((period j:ℂ)*w) = period j * dist z w := by
  rw [stretch,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (period_pos _)]

end CutOverlaps.History.Oriented
