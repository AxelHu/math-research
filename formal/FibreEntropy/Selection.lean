import FibreEntropy.Residual
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max

/-!
# Greedy projection of labelled factors

Labels are distinct. Their integer values and their costs need not be distinct.
In particular a repeated irreducible factor is simply assigned several labels.
-/

open Real

namespace FibreEntropy
noncomputable section

variable {ι : Type*} [DecidableEq ι]

/-- The finite family, current denominator and label used at a step. -/
structure Stage (ι : Type*) where
  pending : Finset ι
  denom : ℕ
  label : ι

namespace Stage

def remainder (v : ι → ℕ) (u : Stage ι) : ℕ :=
  ∏ i ∈ u.pending.erase u.label, v i

def lost (v : ι → ℕ) (u : Stage ι) : ℕ :=
  residual u.denom (u.remainder v)

def nextDen (v : ι → ℕ) (u : Stage ι) : ℕ :=
  u.denom.gcd (u.remainder v)

def total (w : ι → ℝ) (u : Stage ι) : ℝ :=
  ∑ i ∈ u.pending, w i

def ratio (v : ι → ℕ) (w : ι → ℝ) (u : Stage ι) : ℝ :=
  log (u.lost v) / w u.label

variable {v : ι → ℕ} {w : ι → ℝ} {s : Finset ι} {d : ℕ} {x y : ι}

theorem lost_dvd (hd : 0 < d) (hx : x ∈ s) (hv : d ∣ ∏ i ∈ s, v i) :
    lost v ⟨s, d, x⟩ ∣ v x := by
  exact (residual_dvd_iff hd).mpr (by
    change d ∣ (∏ i ∈ s.erase x, v i) * v x
    rwa [s.prod_erase_mul v hx])

theorem lost_dvd_lost (hd : 0 < d) (hx : x ∈ s) (hy : y ∈ s.erase x)
    (hv : d ∣ ∏ i ∈ s, v i) :
    lost v ⟨s, d, y⟩ ∣ lost v ⟨s.erase x, nextDen v ⟨s, d, x⟩, y⟩ := by
  have hxy : x ∈ s.erase y := Finset.mem_erase.mpr
    ⟨(Finset.mem_erase.mp hy).1.symm, hx⟩
  change residual d (∏ i ∈ s.erase y, v i) ∣
    residual (d.gcd (∏ i ∈ s.erase x, v i)) (∏ i ∈ (s.erase x).erase y, v i)
  rw [← (s.erase y).mul_prod_erase v hxy,
      ← (s.erase x).mul_prod_erase v hy, Finset.erase_right_comm (a := y) (b := x)]
  apply residual_mono_remove hd
  rwa [(s.erase x).mul_prod_erase v hy, s.mul_prod_erase v hx]

theorem ratio_mono (hd : 0 < d) (hx : x ∈ s) (hy : y ∈ s.erase x)
    (hv : d ∣ ∏ i ∈ s, v i) (hw : 0 < w y) :
    ratio v w ⟨s, d, y⟩ ≤ ratio v w ⟨s.erase x, nextDen v ⟨s, d, x⟩, y⟩ := by
  have hp : 0 < lost v ⟨s, d, y⟩ := residual_pos hd _
  have hq : 0 < lost v ⟨s.erase x, nextDen v ⟨s, d, x⟩, y⟩ :=
    residual_pos (Nat.gcd_pos_of_pos_left _ hd) _
  exact div_le_div_of_nonneg_right (Real.log_le_log (Nat.cast_pos.mpr hp)
    (Nat.cast_le.mpr (Nat.le_of_dvd hq (lost_dvd_lost hd hx hy hv)))) hw.le

theorem ratio_nonneg (v : ι → ℕ) (hd : 0 < d) (hw : 0 < w x) :
    0 ≤ ratio v w ⟨s, d, x⟩ := by
  have h : 1 ≤ lost v ⟨s, d, x⟩ := residual_pos hd _
  exact div_nonneg (Real.log_nonneg (by exact_mod_cast h)) hw.le

end Stage

open Stage

/-- Every step retains the full divisibility invariant and a lower bound
on the next ratio. The empty list is only valid at denominator one. -/
inductive Plan (v : ι → ℕ) (w : ι → ℝ) :
    Finset ι → ℕ → ℝ → List (Stage ι) → Prop
  | nil (base : ℝ) : Plan v w ∅ 1 base []
  | cons {s : Finset ι} {d : ℕ} {base : ℝ} {x : ι} {tail : List (Stage ι)}
      (hd : 0 < d) (hx : x ∈ s) (hv : d ∣ ∏ i ∈ s, v i)
      (hb : base ≤ ratio v w ⟨s, d, x⟩)
      (hnext : Plan v w (s.erase x) (nextDen v ⟨s, d, x⟩)
        (ratio v w ⟨s, d, x⟩) tail) :
      Plan v w s d base (⟨s, d, x⟩ :: tail)

theorem exists_plan_from {v : ι → ℕ} {w : ι → ℝ} {s : Finset ι} {d : ℕ}
    {base : ℝ} (hw : ∀ i, 0 < w i) (hd : 0 < d) (hv : d ∣ ∏ i ∈ s, v i)
    (hb : ∀ i ∈ s, base ≤ ratio v w ⟨s, d, i⟩) :
    ∃ l, Plan v w s d base l := by
  induction s using Finset.strongInductionOn generalizing d base with
  | _ s ih =>
    by_cases h : s.Nonempty
    · obtain ⟨x, hx, hmin⟩ := s.exists_min_image (fun i => ratio v w ⟨s, d, i⟩) h
      let u : Stage ι := ⟨s, d, x⟩
      have hbound : ∀ y ∈ s.erase x, ratio v w u ≤
          ratio v w ⟨s.erase x, nextDen v u, y⟩ := by
        intro y hy
        exact (hmin y (Finset.erase_subset _ _ hy)).trans (ratio_mono hd hx hy hv (hw y))
      obtain ⟨l, hl⟩ := ih (s.erase x) (Finset.erase_ssubset hx)
        (Nat.gcd_pos_of_pos_left _ hd) (Nat.gcd_dvd_right d _) hbound
      exact ⟨u :: l, .cons hd hx hv (hb x hx) hl⟩
    · have hs := Finset.not_nonempty_iff_eq_empty.mp h
      subst s
      simp only [Finset.prod_empty, Nat.dvd_one] at hv
      subst d
      exact ⟨[], .nil base⟩

theorem exists_plan {v : ι → ℕ} {w : ι → ℝ} {s : Finset ι} {d : ℕ}
    (hw : ∀ i, 0 < w i) (hd : 0 < d) (hv : d ∣ ∏ i ∈ s, v i) :
    ∃ l, Plan v w s d 0 l :=
  exists_plan_from hw hd hv (fun i _ => ratio_nonneg v hd (hw i))

end
end FibreEntropy
