import CutOverlaps.HistoryTiming
import Mathlib.Data.Finset.Sort

/-! Place the chronological schedule on an arbitrary subset of the
actual slots. The interior padding will be used twice, for a strict
gap on the right and for propagation on the left. -/
noncomputable section
open Set MobiusOverlaps.Cuts HolomorphicOverlaps HolomorphicOverlaps.History
  AnalyticOverlaps.Guard
open scoped Classical
namespace CutOverlaps.History
open Components Slots

variable {m ℓ r : ℕ} (S : Finset (Fin m))

def index : Fin S.card ≃o ↥S := S.orderIsoOfFin rfl

def offset (ℓ r : ℕ) (j : Fin m) := j.val * rawLength ℓ r + r*ℓ

def location (ℓ r : ℕ) (i : ℕ) :=
  if h : i < S.card then offset ℓ r (index S ⟨i,h⟩).val else m * rawLength ℓ r

theorem location_at (ℓ r : ℕ) (j : Fin S.card) :
    location S ℓ r j.val = offset ℓ r (index S j).val := by
  rw [location, dif_pos j.isLt]

theorem padding (hℓ : 0 < ℓ) (hr : 0 < r) :
    0 < r*ℓ ∧ ℓ ≤ r*ℓ ∧ r*ℓ+ℓ < rawLength ℓ r := by
  have h : ℓ ≤ r * ℓ := Nat.le_mul_of_pos_left _ hr
  exact ⟨by omega,h,by rw [rawLength,Nat.add_mul,one_mul,Nat.mul_assoc]; omega⟩

theorem offset_bound (hℓ : 0 < ℓ) (hr : 0 < r) (j : Fin m) :
    offset ℓ r j + ℓ < (j.val+1) * rawLength ℓ r := by
  rw [offset, Nat.succ_mul]
  have := (padding hℓ hr).2.2
  omega

def timing (hm : 0 < m) (hℓ : 0 < ℓ) (hr : 0 < r) :
    Timing S.card ℓ (m * rawLength ℓ r) where
  start := location S ℓ r
  head := by
    unfold location offset rawLength
    split <;> positivity
  gap := by
    intro i hi
    rw [location,dif_pos hi]
    apply lt_of_lt_of_le (offset_bound hℓ hr _)
    rw [location]
    split
    next hj =>
      apply le_trans _ (Nat.le_add_right _ _)
      apply Nat.mul_le_mul_right
      exact (index S).strictMono (show (⟨i,hi⟩ : Fin S.card) < ⟨i+1,hj⟩ from Nat.lt_succ_self _)
    next =>
      exact Nat.mul_le_mul_right _ (index S ⟨i,hi⟩).val.isLt
  finish := by rw [location,dif_neg (lt_irrefl _)]

theorem timing_at (hm : 0 < m) (hℓ : 0 < ℓ) (hr : 0 < r) (j : Fin S.card) :
    (timing S hm hℓ hr).start j.val = offset ℓ r (index S j).val := location_at S ℓ r j

variable {k N : ℕ} (t : Timing k ℓ N)

theorem gap_disjoint {i : ℕ} (hi : i ≤ k) (j : Fin k) :
    t.start j.val + ℓ ≤ t.previous i ∨ t.start i ≤ t.start j.val := by
  by_cases h : i ≤ j.val
  · exact .inr (t.start_mono h j.isLt.le)
  left
  cases i with
  | zero => omega
  | succ i =>
    rw [Timing.previous_succ]
    exact Nat.add_le_add_right (t.start_mono (by omega) (by omega)) _

theorem gap_avoids (hm : 0 < m) (hℓ : 0 < ℓ) (hr : 0 < r)
    {i : ℕ} (hi : i ≤ S.card) (j : ↥S) :
    offset ℓ r j.val + ℓ ≤ (timing S hm hℓ hr).previous i ∨
      (timing S hm hℓ hr).start i ≤ offset ℓ r j.val := by
  have p := gap_disjoint (timing S hm hℓ hr) hi ((index S).symm j)
  rwa [timing_at, OrderIso.apply_symm_apply] at p

end CutOverlaps.History
