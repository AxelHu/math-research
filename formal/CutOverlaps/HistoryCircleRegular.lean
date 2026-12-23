import CutOverlaps.HistoryCircleTube

/-! Jet bounds for finitely many products on a common neighborhood. -/

noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace CutOverlaps.History.Circle
open Direct

variable {I : Set ℂ} {s d D k n : ℕ} {C : Fin s → MarkerChart I}
    {r M ε L : ℝ}

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
    {Ψ : ℂ × P → ℂ} {p q : P} {x y : ℂ}

namespace Regular

variable (h : Regular I Ψ n r M)
include h

theorem nn : 0 ≤ M := zero_le_one.trans h.large

theorem smaller {u V : ℝ} (hu : 0 < u) (ur : u ≤ r) (mv : M ≤ V) :
    Regular I Ψ n u V := by
  have sub : tube I P u ⊆ tube I P r := cthickening_mono ur _
  exact ⟨hu,h.large.trans mv,h.hol.mono sub,
    fun j hj z hz y hy => (h.lip j hj z (sub hz) y (sub hy)).trans
      (mul_le_mul_of_nonneg_right mv (norm_nonneg _))⟩

theorem read {y : ℂ} (hx : x ∈ I) (hy : ‖y-x‖ ≤ r) (hp : ‖p‖ ≤ r)
    (hq : ‖q‖ ≤ r) :
    ‖Ψ (y,q) - Ψ (x,p)‖ ≤ M * max ‖y-x‖ ‖q-p‖ := by
  exact h.lip 0 (Nat.zero_le n) _ (inside hx hp) _ (nearby hx hy hq)

theorem spatial (hp : ‖p‖ ≤ r) :
    AnalyticOnNhd ℂ (fun t => Ψ (t,p)) I := by
  intro y hy
  exact (h.hol _ (inside hy hp)).comp_of_eq
    (show AnalyticAt ℂ (fun u : ℂ => (u,p)) y from analyticAt_id.prod analyticAt_const) rfl

theorem change_jet (hp : ‖p‖ ≤ r) (hq : ‖q‖ ≤ r) (hx : x ∈ I)
    {j : ℕ} (hj : j ≤ n) :
    ‖iteratedDeriv j (fun t => Ψ (t,q)) x - iteratedDeriv j (fun t => Ψ (t,p)) x‖ ≤
      M * ‖q-p‖ := by
  have e := h.lip j hj (x,p) (inside hx hp) (x,q) (inside hx hq)
  rw [directJet_eq (h.hol _ (inside hx hp)),directJet_eq (h.hol _ (inside hx hq))] at e
  have eq : ‖(x,q) - (x,p)‖ = ‖q-p‖ := by
    change max ‖x-x‖ ‖q-p‖ = _
    rw [sub_self,norm_zero,max_eq_right (norm_nonneg _)]
  rwa [eq] at e

end Regular

theorem simultaneous [ProperSpace P] (compact : IsCompact I) {A : Type*} [Fintype A]
    (Ψ : A → ℂ × P → ℂ) (n : ℕ)
    (h : ∀ i, ∀ x ∈ I, AnalyticAt ℂ (Ψ i) (x,0)) :
    ∃ r M : ℝ, 0 < r ∧ 1 ≤ M ∧ ∀ i, Regular I (Ψ i) n r M := by
  have all (s : Finset A) :
      ∃ r M : ℝ, 0 < r ∧ 1 ≤ M ∧ ∀ i ∈ s, Regular I (Ψ i) n r M := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,1,zero_lt_one,le_rfl,by simp⟩
    | @insert i s _ ih =>
      obtain ⟨r,M,pos,big,old⟩ := ih
      obtain ⟨t,V,now⟩ := regular compact n (h i)
      have p := lt_min pos now.pos
      refine ⟨min r t,max M V,p,big.trans (le_max_left _ _),?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|mem
      · exact now.smaller p (min_le_right _ _) (le_max_right _ _)
      exact (old _ mem).smaller p (min_le_left _ _) (le_max_left _ _)
  obtain ⟨r,M,p,b,y⟩ := all Finset.univ
  exact ⟨r,M,p,b,fun i => y i (Finset.mem_univ _)⟩


end CutOverlaps.History.Circle
