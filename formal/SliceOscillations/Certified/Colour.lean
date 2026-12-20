import SliceOscillations.Certified.Lattice

/-! A finite colouring certificate. Rows of equal colour must have a forbidden positive difference. -/

noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
namespace SliceOscillations.Certified.Colour

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches Strips

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Lattice

theorem both {p q : Bool} (h : p && q) : p = true ∧ q = true := by
  rwa [Bool.and_eq_true] at h

theorem either {p q : Bool} (h : p || q) : p = true ∨ q = true := by
  rwa [Bool.or_eq_true] at h

def allBelow (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => p n && allBelow p n

theorem test {p : ℕ → Bool} {n : ℕ} (h : allBelow p n) : ∀ i < n, p i = true := by
  induction n with
  | zero => intro i t; omega
  | succ n ih =>
    rw [allBelow,Bool.and_eq_true] at h
    intro i t
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ t) with rfl|r
    · exact h.1
    exact ih h.2 _ r

def tag (code i : ℕ) := code / 13^i % 13

def blocked (l h w : ℤ) (k : ℕ) :=
  let r := (l*k - w - 1) / den
  decide (r*den + w < l*k ∧ h*k + w < (r+1)*den)

def check (l h w : ℤ) (m code : ℕ) :=
  allBelow (fun j => decide (tag code j < m) &&
    allBelow (fun i => decide (tag code i ≠ tag code j) || blocked l h w (j-i)) j) 13

theorem forbid {l h w : ℤ} {k : ℕ} (b : blocked l h w k) :
    ∃ r : ℤ, (r:ℝ)+scaled w < scaled l*k ∧ scaled h*k + scaled w < (r:ℝ)+1 := by
  let r := (l*k - w - 1) / den
  have s : r*den + w < l*k ∧ h*k + w < (r+1)*den := of_decide_eq_true b
  have u : (r:ℝ)*den + w < (l:ℝ)*k := by exact_mod_cast s.1
  have v : (h:ℝ)*k + w < ((r:ℝ)+1)*den := by exact_mod_cast s.2
  refine ⟨r,?_⟩
  norm_num [scaled,den] at u v ⊢
  constructor <;> linarith

theorem cap {S : Finset ℕ} {l h w : ℤ} {t W : ℝ} {m code : ℕ}
    (p : check l h w m code) (r : Pigeon.Rows S) (b : t ∈ Icc (scaled l) (scaled h))
    (a : Rows.Allowed S t W) (d : W ≤ scaled w) : S.card ≤ m := by
  have s (j : ℕ) (q : j ∈ S) := both (test p j (r j q))
  have diff (i j : ℕ) (u : i ∈ S) (v : j ∈ S) (k : i < j) : tag code i ≠ tag code j := by
    have g := either (test (s j v).2 i k)
    rcases g with g|g
    · exact of_decide_eq_true g
    obtain ⟨z,u₁,u₂⟩ := forbid g
    have f := mul_le_mul_of_nonneg_right b.1 (Nat.cast_nonneg (α := ℝ) (j-i))
    have e := mul_le_mul_of_nonneg_right b.2 (Nat.cast_nonneg (α := ℝ) (j-i))
    exact (Rows.between (a _ (Thin.gap u v k)) (m := z) (by linarith) (by linarith)).elim
  rw [← Finset.card_range m]
  refine Finset.card_le_card_of_injOn (tag code) ?_ ?_
  · exact fun j q => Finset.mem_range.mpr (of_decide_eq_true (s j q).1)
  intro i u j v e
  rcases lt_trichotomy i j with f|f|f
  · exact (diff i j u v f e).elim
  · exact f
  exact (diff j i v u f e.symm).elim

end SliceOscillations.Certified.Colour
