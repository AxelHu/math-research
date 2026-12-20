import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Avoiding the zero list with two separated blocks

Only the centers of the binary word images need to be separated.
The number of bad centers is bounded by the number of listed zeros.
-/

noncomputable section
namespace AnalyticOverlaps.Field

open Set Metric

/-- The input list of blocks is in outer-to-inner order. -/
def binary (B : Bool → ℂ → ℂ) : (m : ℕ) → (Fin m → Bool) → ℂ → ℂ
  | 0, _ => id
  | m + 1, w => B (w 0) ∘ binary B m (fun i => w i.succ)

structure Separated (B : Bool → ℂ → ℂ) (J : Set ℂ) (σ d : ℝ) : Prop where
  origin : 0 ∈ J
  maps : ∀ i, MapsTo (B i) J J
  lower : ∀ i, ∀ x ∈ J, ∀ y ∈ J, σ * dist x y ≤ dist (B i x) (B i y)
  gap : ∀ i j, i ≠ j → ∀ x ∈ J, ∀ y ∈ J, d ≤ dist (B i x) (B j y)
  positive : 0 < σ
  small : σ ≤ 1
  distinct : 0 < d

variable {B : Bool → ℂ → ℂ} {J : Set ℂ} {σ d : ℝ} {m : ℕ}

namespace Separated

lemma maps_binary (h : Separated B J σ d) (w : Fin m → Bool) :
    MapsTo (binary B m w) J J := by
  induction m with
  | zero => exact mapsTo_id _
  | succ m ih => exact (h.maps _).comp (ih (fun i => w i.succ))

lemma centers (h : Separated B J σ d) {u v : Fin m → Bool} (hne : u ≠ v) :
    d * σ ^ m ≤ dist (binary B m u 0) (binary B m v 0) := by
  induction m with
  | zero => exact (hne (funext fun i => Fin.elim0 i)).elim
  | succ m ih =>
    have hu := h.maps_binary (fun i : Fin m => u i.succ) h.origin
    have hv := h.maps_binary (fun i : Fin m => v i.succ) h.origin
    by_cases h0 : u 0 = v 0
    · have ht : (fun i : Fin m => u i.succ) ≠ (fun i => v i.succ) := by
        intro heq
        apply hne
        funext i
        refine Fin.cases h0 (fun j => congrFun heq j) i
      simp only [binary, Function.comp_apply, h0]
      rw [pow_succ, ← mul_assoc, mul_comm _ σ]
      exact (mul_le_mul_of_nonneg_left (ih ht) h.positive.le).trans (h.lower _ _ hu _ hv)
    · exact (mul_le_of_le_one_right h.distinct.le
        (pow_le_one₀ h.positive.le h.small)).trans (h.gap _ _ h0 _ hu _ hv)

/-- Every point in the selected closed disk keeps a definite distance
from the whole zero list. The empty list is allowed. -/
theorem avoid (h : Separated B J σ d) (Z : Finset ℂ) (hcard : Z.card < 2 ^ m) :
    ∃ w : Fin m → Bool, ∀ z ∈ closedBall (binary B m w 0) (d * σ ^ m / 4),
      ∀ r ∈ Z, d * σ ^ m / 4 ≤ dist z r := by
  classical
  let c : (Fin m → Bool) → ℂ := fun w => binary B m w 0
  have hgood : ∃ w, ∀ r ∈ Z, d * σ ^ m / 2 ≤ dist (c w) r := by
    by_contra! hfail
    have hsel (w : Fin m → Bool) : ∃ r : Z, dist (c w) r < d * σ ^ m / 2 := by
      obtain ⟨r, hr, hr'⟩ := hfail w
      exact ⟨⟨r, hr⟩, hr'⟩
    choose f hf using hsel
    have hinj : Function.Injective f := by
      intro u v huv
      by_contra hne
      have ht := dist_triangle (c u) (f u) (c v)
      have hs : d * σ ^ m ≤ dist (c u) (c v) := h.centers hne
      rw [dist_comm (f u : ℂ) (c v), huv] at ht
      have hu := hf u
      rw [huv] at hu
      linarith [hf v]
    have hc : 2 ^ m ≤ Z.card := by simpa using Fintype.card_le_of_injective f hinj
    exact (not_le.mpr hcard) hc
  obtain ⟨w, hw⟩ := hgood
  refine ⟨w, ?_⟩
  intro z hz r hr
  have hdist : dist (c w) z ≤ d * σ ^ m / 4 := by
    rw [dist_comm]
    exact mem_closedBall.mp hz
  linarith [hw r hr, dist_triangle (c w) z r]

end Separated
end AnalyticOverlaps.Field
