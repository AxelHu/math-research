import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Atomic entries have their own labels, so multiplicities are retained.
The index type may be empty. Zero entries of a sequence can be dropped. -/

noncomputable section
namespace AtomPerturbations

/-- Unscaled tail of a perturbation. Positive ratios are summable, with no
common upper bound needed in the definition. -/
structure Tail where
  Index : Type
  size : Index → ℝ
  pos : ∀ i, 0 < size i
  summable : Summable size
  diffuse : ℝ
  diffuse_nonneg : 0 ≤ diffuse

namespace Tail

/-- Remove all zero padding from a summable sequence. -/
def ofSeq (v : ℕ → ℝ) (_hv : ∀ i, 0 ≤ v i) (hs : Summable v) (d : ℝ) (hd : 0 ≤ d) : Tail where
  Index := {i // 0 < v i}
  size i := v i
  pos i := i.property
  summable := hs.subtype _
  diffuse := d
  diffuse_nonneg := hd

/-- Only the first tail datum sees the diffuse coordinate. -/
def power (x : Tail) (k : ℕ) : ℝ := ∑' i, x.size i ^ k

def mass (x : Tail) : ℝ := ∑' i, x.size i

def total (x : Tail) : ℝ := x.diffuse + x.mass

def moment (x : Tail) (k : ℕ) : ℝ := if k = 1 then x.total else x.power k

/-- Agreement up to relabelling of the positive entries. -/
def Matches (x y : Tail) : Prop :=
  x.diffuse = y.diffuse ∧ ∃ e : x.Index ≃ y.Index, ∀ i, y.size (e i) = x.size i

theorem ofSeq_power (v : ℕ → ℝ) (hv : ∀ i, 0 ≤ v i) (hs : Summable v)
    (d : ℝ) (hd : 0 ≤ d) {k : ℕ} (hk : 1 ≤ k) :
    (ofSeq v hv hs d hd).power k = ∑' i, v i ^ k := by
  refine (tsum_subtype {i | 0 < v i} (fun i => v i ^ k)).trans ?_
  apply tsum_congr
  intro i
  by_cases hi : 0 < v i
  · exact Set.indicator_of_mem (show i ∈ {i | 0 < v i} from hi) _
  · have hz : v i = 0 := le_antisymm (le_of_not_gt hi) (hv i)
    rw [Set.indicator_of_notMem (show i ∉ {i | 0 < v i} from hi), hz, zero_pow (show k ≠ 0 by omega)]

theorem ofSeq_total (v : ℕ → ℝ) (hv : ∀ i, 0 ≤ v i) (hs : Summable v)
    (d : ℝ) (hd : 0 ≤ d) :
    (ofSeq v hv hs d hd).total = d + ∑' i, v i := by
  have h := ofSeq_power v hv hs d hd (k := 1) le_rfl
  simp only [power, pow_one] at h
  exact congrArg (d + ·) h

theorem size_le_mass (x : Tail) (i : x.Index) : x.size i ≤ x.mass :=
  x.summable.le_tsum i fun j _ => (x.pos j).le

theorem mass_nonneg (x : Tail) : 0 ≤ x.mass :=
  tsum_nonneg fun i => (x.pos i).le

theorem summable_power (x : Tail) {k : ℕ} (hk : 1 ≤ k) :
    Summable fun i => x.size i ^ k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  refine Summable.of_nonneg_of_le (fun i => pow_nonneg (x.pos i).le _) ?_
    (x.summable.mul_left (x.mass ^ j))
  intro i
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (x.pos i).le (x.size_le_mass i) j)
    (x.pos i).le

theorem power_of_equiv {x y : Tail} (e : x.Index ≃ y.Index)
    (he : ∀ i, y.size (e i) = x.size i) (k : ℕ) : x.power k = y.power k := by
  simpa only [he, power] using e.tsum_eq (fun j => y.size j ^ k)

theorem Matches.moment_eq {x y : Tail} (h : x.Matches y) (k : ℕ) :
    x.moment k = y.moment k := by
  obtain ⟨hd, e, he⟩ := h
  have hm : x.mass = y.mass := by
    simpa only [mass, he] using e.tsum_eq y.size
  simp only [moment, total, hd, hm, power_of_equiv e he]

end Tail
end AtomPerturbations
