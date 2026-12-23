import CutOverlaps.HistoryScanDense

/-! A discrete replacement for the differentiable test. Clip
only the final partial step in either direction. No derivative
of the observed function and no measurable integer selection
depending on the observation are needed. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components


namespace Walk
open scoped BigOperators

variable {M : ℕ} {s r C ε : ℝ} {g : ℂ → ℝ}

def segment (f : ℝ → ℝ) (M : ℕ) (s : ℝ) :=
  ∑ k ∈ Finset.range M, clip (s-k) * (f (k+1) - f k)

theorem whole (f : ℝ → ℝ) (s : ℝ) (h : M ≤ s) :
    segment f M s = f M - f 0 := by
  have eq (k : ℕ) (hk : k ∈ Finset.range M) : clip (s-k) = 1 := by
    have le : (k:ℝ)+1 ≤ M := by exact_mod_cast Finset.mem_range.mp hk
    rw [clip,min_eq_left (by linarith),max_eq_right zero_le_one]
  unfold segment
  refine (Finset.sum_congr rfl (g := fun k => f (↑(k+1:ℕ)) - f k)
    fun k hk => by simp [eq k hk]).trans ?_
  simpa using Finset.sum_range_sub (fun k : ℕ => f k) M

theorem partial_step (f : ℝ → ℝ) (pos : 0 ≤ ε)
    (lip : ∀ a b, |f a - f b| ≤ ε*|a-b|) (hs : 0 ≤ s) (endpt : s ≤ M) :
    |segment f M s - (f s - f 0)| ≤ 2*ε := by
  induction M with
  | zero =>
    rw [show s = 0 by rw [Nat.cast_zero] at endpt; exact le_antisymm endpt hs]
    simp [segment,pos]
  | succ m ih =>
    rw [segment,Finset.sum_range_succ]
    by_cases h : s ≤ m
    · rw [show clip (s-m) = 0 by
        rw [clip,max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr h))],zero_mul,add_zero]
      exact ih h
    have lo := (not_le.mp h).le
    rw [Nat.cast_succ] at endpt
    have a := whole f s lo
    unfold segment at a
    rw [a]
    have x := lip (m+1) m
    rw [add_sub_cancel_left,abs_one,mul_one] at x
    have y := (lip s m).trans (mul_le_of_le_one_right pos (abs_le.mpr (by constructor <;> linarith)))
    let t := clip (s-m)
    have lt : |t * (f (m+1) - f m)| ≤ ε := by
      rw [abs_mul,abs_of_nonneg (clip_range _).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (clip_range _).2).trans x
    unfold t at lt
    exact abs_le.mpr ⟨by linarith only [(abs_le.mp lt).1,(abs_le.mp y).2],
      by linarith only [(abs_le.mp lt).2,(abs_le.mp y).1]⟩

def weight (M k : ℕ) (s : ℝ) := clip (s+M-k) - clip ((M:ℝ)-k)

theorem weight_bound (M k : ℕ) (s : ℝ) : |weight M k s| ≤ 1 := by
  have h := clip_range (s+M-k)
  have t := clip_range ((M:ℝ)-k)
  exact abs_le.mpr ⟨by unfold weight; linarith only [h.1,t.2],
    by unfold weight; linarith only [h.2,t.1]⟩

theorem weight_speed (M k : ℕ) (s t : ℝ) : |weight M k s - weight M k t| ≤ |s-t| := by
  rw [weight,weight,sub_sub_sub_cancel_right]
  simpa only [sub_sub_sub_cancel_right,add_sub_add_right_eq_sub] using
    clip_speed (s+M-k) (t+M-k)

end Walk

end CutOverlaps.History.Sets.Scan
