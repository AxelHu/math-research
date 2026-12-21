import PinnedFourier.RecordsBranch

/-! The coarse populations are finite sets, not numerical upper bounds.
The subdivision, depth and projection data may change at every parent.
A cover suffices at each transition, so further exclusions are harmless. -/

open Finset
noncomputable section
namespace PinnedFourier.Records

structure Chain (α V β : Type*) where
  active : ℕ → Finset (Octet α)
  next : ℕ → Octet α → Finset (Octet α)
  step : ℕ → Octet α → Step α V β
  weight : ℕ → α → ℝ
  mass : ℕ → ℝ
  factor : ℕ → ℝ

namespace Chain
variable {α V β : Type*} (L : Chain α V β) [DecidableEq α] [DecidableEq V] [DecidableEq β]

structure Legal (n : ℕ) : Prop where
  pos : ∀ j ≤ n, 0 < L.mass j
  nonneg : ∀ j < n, 0 ≤ L.factor j
  cover : ∀ j < n, L.active (j+1) ⊆ (L.active j).biUnion (L.next j)
  locate : ∀ j < n, ∀ z ∈ L.active j, (L.step j z).Located (L.next j z)
  family : ∀ j < n, ∀ z ∈ L.active j,
    (L.step j z).Families (L.weight (j+1)) (L.mass j) (L.mass (j+1))
  loss : ∀ j < n, ∀ z ∈ L.active j, (L.step j z).loss ≤ L.factor j

def potential (j : ℕ) : ℝ :=
  ((L.active j).card : ℝ)^4 * L.mass j ^ 31

def cumulative (n : ℕ) : ℝ := ∏ j ∈ range n, L.factor j

theorem cumulative_nonneg {n : ℕ} (h : L.Legal n) : 0 ≤ L.cumulative n :=
  prod_nonneg fun j hj => h.nonneg j (mem_range.mp hj)

theorem step_bound {n : ℕ} (h : L.Legal n) {j : ℕ} (hj : j < n) :
    L.potential (j+1) ≤ L.potential j * L.factor j := by
  have hcov := h.cover j hj
  rcases (L.active j).eq_empty_or_nonempty with hempty|hne
  · have hnext : L.active (j+1) = ∅ := by simpa [hempty] using hcov
    simp [potential,hempty,hnext]
  obtain ⟨z,hz,hmax⟩ := exists_max_image (L.active j) (fun x => (L.next j x).card) hne
  have hcount : ((L.active (j+1)).card : ℝ) ≤
      ((L.active j).card : ℝ) * ((L.next j z).card : ℝ) := by
    have hnat : (L.active (j+1)).card ≤ (L.active j).card * (L.next j z).card := by
      apply ((card_le_card hcov).trans card_biUnion_le).trans
      simpa using (sum_le_sum hmax)
    exact_mod_cast hnat
  have hp := h.pos j hj.le
  have hq := h.pos (j+1) hj
  have hb := ((L.step j z).next_four (h.locate j hj z hz) (h.family j hj z hz) hq).trans
    (mul_le_mul_of_nonneg_left (h.loss j hj z hz) (pow_nonneg hp.le 31))
  unfold potential
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hcount 4)
    (pow_nonneg hq.le 31)).trans
  rw [mul_pow,mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

theorem iterate_bound {n : ℕ} (h : L.Legal n) {j : ℕ} (hj : j ≤ n) :
    L.potential j ≤ L.potential 0 * L.cumulative j := by
  induction j with
  | zero => simp [cumulative]
  | succ j ih =>
    apply (L.step_bound h hj).trans
    rw [cumulative,prod_range_succ,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (ih (Nat.le_of_succ_le hj)) (h.nonneg j hj)

end Chain
end PinnedFourier.Records
