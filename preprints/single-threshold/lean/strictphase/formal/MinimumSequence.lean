import MomentCorrections
import Annulus

noncomputable section
namespace FlagRecovery.Barrier
open Finset

open Filter Topology

namespace Chain

variable {S I : Type*} [Fintype I] {P : Chain S I}
    {g : S → I → ℝ} {a : ℝ}

/-- A nonpositive limiting variance produces a nonnegative potential
    approaching zero and paying for the squared increments at each edge. -/
theorem minimum_sequence (base : S)
    (h₂ : P.Decays (fun s => P.second g s - a)) (ha : a ≤ 0) :
    ∃ H : S → ℝ, (∀ s, 0 ≤ H s) ∧
      (∀ s, P.second g s + P.step H s ≤ H s) ∧
      ∃ u : ℕ → S, Tendsto (fun n => H (u n)) atTop (𝓝 0) := by
  let h := P.poisson (fun s => P.second g s - a)
  let m := sInf (Set.range h)
  obtain ⟨L,_,bh⟩ := h₂.bound
  have lower : BddBelow (Set.range h) := by
    refine ⟨-L, ?_⟩
    rintro _ ⟨s,rfl⟩
    exact (abs_le.mp (bh s)).1
  refine ⟨fun s => h s - m, fun s =>
    sub_nonneg.mpr (csInf_le lower (Set.mem_range_self s)), fun s => ?_, ?_⟩
  · rw [P.step_sub h (fun _ => m), P.step_const]
    have eq : h s = P.second g s - a + P.step h s := h₂.equation s
    linarith
  · obtain ⟨y,_,lim,mem⟩ := exists_seq_tendsto_sInf
      (show (Set.range h).Nonempty from ⟨h base, Set.mem_range_self base⟩) lower
    choose u hu using mem
    refine ⟨u, ?_⟩
    have l : Tendsto y atTop (𝓝 m) := lim
    change Tendsto (fun n => h (u n) - m) atTop (𝓝 0)
    simp only [hu]
    simpa only [sub_self] using l.sub_const m

theorem edge_gap {H : S → ℝ} (pos : ∀ s, 0 ≤ H s)
    (dom : ∀ s, P.second g s + P.step H s ≤ H s) (s : S) (i : I) :
    P.p s i * ((P.corrected g s i)^2 + H (P.move s i)) ≤ H s := by
  have h : P.p s i * ((P.corrected g s i)^2 + H (P.move s i)) ≤
      ∑ j, P.p s j * ((P.corrected g s j)^2 + H (P.move s j)) :=
    single_le_sum (f := fun j => P.p s j * ((P.corrected g s j)^2 + H (P.move s j)))
      (fun j _ => mul_nonneg (P.nonneg s j) (add_nonneg (sq_nonneg _) (pos _)))
      (mem_univ i)
  simp only [mul_add, sum_add_distrib] at h
  rw [mul_add]
  exact h.trans (dom s)

theorem edge_tendsto {H : S → ℝ} (pos : ∀ s, 0 ≤ H s)
    (dom : ∀ s, P.second g s + P.step H s ≤ H s) (i : I)
    {p : ℝ} (hp : 0 < p) (lb : ∀ s, p ≤ P.p s i)
    {u : ℕ → S} (hu : Tendsto (fun n => H (u n)) atTop (𝓝 0)) :
    Tendsto (fun n => H (P.move (u n) i)) atTop (𝓝 0) ∧
    Tendsto (fun n => P.corrected g (u n) i) atTop (𝓝 0) := by
  have bound (s : S) : (P.corrected g s i)^2 + H (P.move s i) ≤ H s / p := by
    rw [le_div_iff₀ hp, mul_comm]
    exact (mul_le_mul_of_nonneg_right (lb s)
      (add_nonneg (sq_nonneg _) (pos _))).trans (edge_gap pos dom s i)
  have l : Tendsto (fun n => H (u n) / p) atTop (𝓝 0) := by
    simpa only [zero_div] using hu.div_const p
  constructor
  · exact squeeze_zero (fun _ => pos _) (fun n =>
      (le_add_of_nonneg_left (sq_nonneg _)).trans (bound (u n))) l
  have l' : Tendsto (fun n => (P.corrected g (u n) i)^2) atTop (𝓝 0) :=
    squeeze_zero (fun _ => sq_nonneg _) (fun n =>
      (le_add_of_nonneg_right (pos _)).trans (bound (u n))) l
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero] using l'.sqrt

end Chain
end FlagRecovery.Barrier
