module
public import CommutingLifts.PointedBlocksNewton

/-!
# Shorter sampling via the two fixed linear factors
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace PointedBlocks

open Finset
open scoped Classical

namespace Series

open Polynomial

variable {K : Type*} [Field K]

def shortDen (m R : ℕ) : K[X] :=
  (1 - X) ^ 2 * period m ^ (R - 1)

def Brief (m R : ℕ) (s : PowerSeries K) : Prop :=
  ∃ A : K[X], A.natDegree ≤ (R - 1) * m ∧
    ↑A = (↑(shortDen m R : K[X]) : PowerSeries K) * s

theorem brief_term {m R : ℕ} (hm : 0 < m) {l : List K} (hr : l.length + 1 ≤ R)
    (hl : roots m l) {w : K} {s : PowerSeries K}
    (eq : ↑(den l) * s = ↑(C w * (exterior l).1)) : Brief m R s := by
  let q := fill m l * period m ^ (R - (l.length + 1))
  have he : den l * q = shortDen m R := by
    have h : den l = (1 - X) ^ 2 * factors l := by
      simp [den, factors, factor, pow_two, mul_assoc]
    unfold q shortDen
    rw [h, mul_assoc, ← mul_assoc (factors l), fill_cancel hl, ← pow_add,
      show l.length + (R - (l.length + 1)) = R - 1 by omega]
  refine ⟨C w * (exterior l).1 * q, ?_, ?_⟩
  · refine natDegree_mul_le.trans ((Nat.add_le_add
      (natDegree_mul_le.trans (Nat.add_le_add (le_refl _) (exterior_bound l).1))
      (natDegree_mul_le.trans (Nat.add_le_add (fill_bound m l)
        (natDegree_pow_le.trans (Nat.mul_le_mul_left _ (period_bound m)))))).trans ?_)
    rw [natDegree_C, zero_add, Nat.mul_sub, mul_one, Nat.sub_mul, Nat.sub_mul,
      Nat.add_mul, one_mul]
    have h₁ := Nat.le_mul_of_pos_right l.length hm
    have h₂ := Nat.mul_le_mul_right m hr
    rw [Nat.add_mul, one_mul] at h₂
    omega
  · rw [Polynomial.coe_mul, ← eq, ← he, Polynomial.coe_mul (den l) q]
    ring

theorem Brief.add {m R : ℕ} {s u : PowerSeries K} (hs : Brief m R s) (hu : Brief m R u) :
    Brief m R (s + u) := by
  obtain ⟨A, hA, he⟩ := hs
  obtain ⟨B, hB, hf⟩ := hu
  refine ⟨A + B, natDegree_add_le_of_degree_le hA hB, ?_⟩
  rw [Polynomial.coe_add, he, hf, mul_add]

theorem brief_aggregate {I : Type*} {m R : ℕ} (hm : 0 < m)
    (l : I → List K) (w : I → K) (v : I → PowerSeries K)
    (hr : ∀ i, (l i).length + 1 ≤ R) (hl : ∀ i, roots m (l i))
    (eq : ∀ i, ↑(den (l i)) * v i = ↑(C (w i) * (exterior (l i)).1)) (s : Finset I) :
    Brief m R (∑ i ∈ s, v i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty]
    exact ⟨0, by simp, by simp⟩
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (brief_term hm (hr i) (hl i) (eq i)).add ih

theorem cancel_one {a s u : PowerSeries K} (ha : PowerSeries.constantCoeff a = 1)
    (h : a * s = a * u) : s = u := by
  suffices a * (s - u) = 0 → s - u = 0 by
    exact sub_eq_zero.mp (this (by rw [mul_sub, h, sub_self]))
  generalize s - u = x
  intro hx
  ext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hn := congrArg (PowerSeries.coeff n) hx
    rw [PowerSeries.coeff_mul, Finset.sum_eq_single_of_mem (0, n)
      (Finset.mem_antidiagonal.mpr (zero_add n)), PowerSeries.coeff_zero_eq_constantCoeff,
      ha, one_mul, map_zero] at hn
    · exact hn
    · rintro ⟨i, j⟩ hij hne
      have e := Finset.mem_antidiagonal.mp hij
      simp only [ne_eq, Prod.mk.injEq] at hne
      change i + j = n at e
      exact mul_eq_zero_of_right _ (ih j (by omega))

theorem brief_identify {m R : ℕ} (hm : 0 < m) {s u : PowerSeries K}
    (hs : Brief m R s) (hu : Brief m R u)
    (h : agrees s u ((R-1) * m + 1)) : s = u := by
  obtain ⟨A, ha, h₁⟩ := hs
  obtain ⟨B, hb, h₂⟩ := hu
  have he := short (Nat.lt_succ_of_le ha) (Nat.lt_succ_of_le hb)
    (by rw [h₁, h₂]; exact multiply h _)
  have hc : PowerSeries.constantCoeff (↑(shortDen m R : K[X]) : PowerSeries K) = 1 := by
    simp [shortDen, period, hm.ne']
  apply cancel_one hc
  rw [← h₁, ← h₂, he]

end Series

end PointedBlocks

end
end CommutingLifts
