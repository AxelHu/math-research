import CutOverlaps.HistoryJetBound
import DistinctPressure.DirectMixed
import Mathlib.Analysis.Normed.Module.Convex

/-! The finite-dimensional jets of analytic marker products are
bounded and Lipschitz on a common tube, including the endpoints. -/

noncomputable section
open Set Filter Topology
open scoped Classical
namespace CutOverlaps.History.Jet

variable {n : ℕ} {g f : ℝ → ℝ} {x M V v : ℝ}
open Metric DistinctPressure
local notation "seg" => Icc (0:ℝ) 1
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {Ψ : ℝ × P → ℝ} {r : ℝ} {p q : P}

def tube (P : Type*) [NormedAddCommGroup P] (r : ℝ) :=
  cthickening r (seg ×ˢ ({0} : Set P))

omit [NormedSpace ℝ P] in
theorem nearby {y : ℝ} (hx : x ∈ seg) (hy : |y-x| ≤ r) (hp : ‖p‖ ≤ r) :
    (y,p) ∈ tube P r := by
  refine mem_cthickening_of_dist_le _ (x,0) _ _ ⟨hx,rfl⟩ ?_
  change max (dist y x) (dist p 0) ≤ r
  rw [Real.dist_eq,dist_zero_right]
  exact max_le hy hp

omit [NormedSpace ℝ P] in
theorem inside (hx : x ∈ seg) (hp : ‖p‖ ≤ r) : (x,p) ∈ tube P r :=
  nearby hx (by simpa using (norm_nonneg p).trans hp) hp

structure Regular (Ψ : ℝ × P → ℝ) (n : ℕ) (r M : ℝ) : Prop where
  pos : 0 < r
  large : 1 ≤ M
  hol : AnalyticOnNhd ℝ Ψ (tube P r)
  bound : ∀ j ≤ n, ∀ z ∈ tube P r, ‖directJet j Ψ z‖ ≤ M
  lip : ∀ j ≤ n, ∀ z ∈ tube P r, ∀ y ∈ tube P r,
    ‖directJet j Ψ y - directJet j Ψ z‖ ≤ M * ‖y-z‖

theorem regular [FiniteDimensional ℝ P] (n : ℕ)
    (h : ∀ x ∈ seg, AnalyticAt ℝ Ψ (x,0)) :
    ∃ r M : ℝ, Regular Ψ n r M := by
  letI := FiniteDimensional.proper_real P
  have compact : IsCompact (seg ×ˢ ({0} : Set P)) := isCompact_Icc.prod isCompact_singleton
  obtain ⟨r,pr,sub⟩ := compact.exists_cthickening_subset_open (isOpen_analyticAt ℝ Ψ)
    (by rintro ⟨x,p⟩ ⟨hx,hp⟩; change p = 0 at hp; subst p; exact h x hx)
  have hc : IsCompact (tube P r) := compact.cthickening
  have cv : Convex ℝ (tube P r) :=
    ((convex_Icc _ _).prod (convex_singleton _)).cthickening r
  have an (j : ℕ) : AnalyticOnNhd ℝ (directJet j Ψ) (tube P r) :=
    fun _ hz => directJet_analyticAt (sub hz) j
  have terms (j : Fin (n+1)) : ∃ b : ℝ, ∀ z ∈ tube P r,
      ‖directJet j Ψ z‖ ≤ b ∧ ‖fderiv ℝ (directJet j Ψ) z‖ ≤ b := by
    obtain ⟨u,ub⟩ := hc.exists_bound_of_continuousOn (an j).continuousOn
    have hf : ContinuousOn (fderiv ℝ (directJet j Ψ)) (tube P r) :=
      fun z hz => (an j z hz).fderiv.continuousAt.continuousWithinAt
    obtain ⟨v,vb⟩ := hc.exists_bound_of_continuousOn hf
    exact ⟨max u v,fun z hz =>
      ⟨(ub z hz).trans (le_max_left _ _),(vb z hz).trans (le_max_right _ _)⟩⟩
  choose b hb using terms
  obtain ⟨M,big⟩ := (Set.finite_range b).bddAbove
  have hi (j : Fin (n+1)) := (big (mem_range_self j)).trans (le_max_right 1 M)
  refine ⟨r,max 1 M,pr,le_max_left _ _,fun _ hz => sub hz,?_,?_⟩
  · intro j hj z hz
    exact (hb ⟨j,Nat.lt_succ_of_le hj⟩ z hz).1.trans (hi _)
  intro j hj z hz y hy
  exact cv.norm_image_sub_le_of_norm_fderiv_le
    (fun w hw => (an j w hw).differentiableAt)
    (fun w hw => (hb ⟨j,Nat.lt_succ_of_le hj⟩ w hw).2.trans (hi _)) hz hy

end CutOverlaps.History.Jet
