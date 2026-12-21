import IrregularPins.TwoCosts
import PairedEntropy.Choices

/-! The least minimizing depth, classification of pins, and the deterministic zoom clock. -/

noncomputable section
open Finset SpreadProjections PinnedProfiles PairedEntropy Real
open scoped Classical

namespace IrregularPins


/-- Ties in the height are resolved by the natural order on the indices. -/
def firstMin (D : ℕ) (a : ℕ → ℝ) : Fin (D+1) :=
  let i := Classical.choose (exists_min_image (range (D+1)) a (nonempty_range_add_one))
  let T := (range (D+1)).filter (fun j => a j = a i)
  have hi : i ∈ range (D+1) :=
    (Classical.choose_spec (exists_min_image (range (D+1)) a nonempty_range_add_one)).1
  have hn : T.Nonempty := ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩
  ⟨T.min' hn,mem_range.mp (mem_filter.mp (min'_mem T hn)).1⟩

theorem firstMin_rule (D : ℕ) (a : ℕ → ℝ) {j : ℕ} (hj : j ≤ D) :
    a (firstMin D a) ≤ a j ∧ (a j = a (firstMin D a) → (firstMin D a).val ≤ j) := by
  let i := Classical.choose (exists_min_image (range (D+1)) a nonempty_range_add_one)
  have hi : i ∈ range (D+1) ∧ ∀ x ∈ range (D+1), a i ≤ a x :=
    Classical.choose_spec (exists_min_image (range (D+1)) a nonempty_range_add_one)
  let T := (range (D+1)).filter (fun j => a j = a i)
  have hn : T.Nonempty := ⟨i,mem_filter.mpr ⟨hi.1,rfl⟩⟩
  have he : a (firstMin D a) = a i := (mem_filter.mp (min'_mem T hn)).2
  have hj' : j ∈ range (D+1) := mem_range.mpr (Nat.lt_succ_of_le hj)
  exact ⟨he.le.trans (hi.2 j hj'),fun h => min'_le T j (mem_filter.mpr ⟨hj',h.trans he⟩)⟩

def height (I : ℕ → ℝ) (q ζ : ℝ) (i : ℕ) := I i - (q+ζ)*bits i

def splitClass (I : ℕ → ℝ) (q ζ N : ℝ) (D : ℕ) : Option (Fin (D+1)) :=
  if I D ≤ q*bits D+ζ*N then none else some (firstMin D (height I q ζ))

theorem low_class {I : ℕ → ℝ} {q ζ N : ℝ} {D : ℕ} :
    splitClass I q ζ N D = none ↔ I D ≤ q*bits D+ζ*N := by
  unfold splitClass
  split <;> simp_all

theorem high_class {I : ℕ → ℝ} {q ζ N : ℝ} {D : ℕ} {r : Fin (D+1)}
    (h : splitClass I q ζ N D = some r) :
    q*bits D+ζ*N < I D ∧ ∀ i ≤ D, (q+ζ)*(bits i-bits r) ≤ I i-I r := by
  unfold splitClass at h
  split at h
  · contradiction
  rename_i hu
  cases Option.some.inj h
  refine ⟨not_le.mp hu,fun i hi => ?_⟩
  have ht := (firstMin_rule D (height I q ζ) hi).1
  unfold height at *
  linarith only [ht]

def zoomFraction (d ζ : ℝ) := ζ/(4*d)

theorem zoom_time {I : ℕ → ℝ} {d q ζ N e : ℝ} {D : ℕ} {r : Fin (D+1)}
    (hd : 0 < d) (hq : 0 ≤ q) (hz : 0 ≤ ζ) (hh : bits D ≤ N/2)
    (he : 8*e ≤ ζ*N) (h₀ : I 0 ≤ e) (hr : I D-I r ≤ d*(bits D-bits r)+e)
    (h : splitClass I q ζ N D = some r) :
    zoomFraction d ζ*N ≤ bits D-bits r := by
  have h₁ := (high_class h).2 0 (Nat.zero_le D)
  have h₂ := (high_class h).1
  have h₃ : bits r ≤ bits D := by
    apply mul_le_mul_of_nonneg_right _ (log_nonneg (by norm_num : (1:ℝ) ≤ 2))
    exact_mod_cast Nat.le_of_lt_succ r.isLt
  rw [show bits 0 = 0 by simp [bits]] at h₁
  rw [zoomFraction,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [h₁,h₂,he,h₀,hr,mul_le_mul_of_nonneg_left hh hz,
    mul_nonneg (add_nonneg hq hz) (sub_nonneg.mpr h₃)]

end IrregularPins
