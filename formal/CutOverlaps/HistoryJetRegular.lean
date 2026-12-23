import CutOverlaps.HistoryJetBox

/-! Spatial jet errors and value errors travel in the same
product norm on the parameter and input coordinates. -/

noncomputable section
open Set Filter Topology
open scoped Classical
namespace CutOverlaps.History.Jet

variable {n : ℕ} {g f : ℝ → ℝ} {x M V v : ℝ}
open Metric DistinctPressure
local notation "seg" => Icc (0:ℝ) 1
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {Ψ : ℝ × P → ℝ} {r : ℝ} {p q : P}

namespace Regular

variable (h : Regular Ψ n r M)
include h

theorem nn : 0 ≤ M := zero_le_one.trans h.large

theorem smaller {u V : ℝ} (hu : 0 < u) (ur : u ≤ r) (mv : M ≤ V) :
    Regular Ψ n u V := by
  have sub : tube P u ⊆ tube P r := cthickening_mono ur _
  exact ⟨hu,h.large.trans mv,h.hol.mono sub,
    fun j hj z hz => (h.bound j hj z (sub hz)).trans mv,
    fun j hj z hz y hy => (h.lip j hj z (sub hz) y (sub hy)).trans
      (mul_le_mul_of_nonneg_right mv (norm_nonneg _))⟩

theorem read {y : ℝ} (hx : x ∈ seg) (hy : |y-x| ≤ r) (hp : ‖p‖ ≤ r)
    (hq : ‖q‖ ≤ r) :
    |Ψ (y,q) - Ψ (x,p)| ≤ M * max |y-x| ‖q-p‖ := by
  rw [←Real.norm_eq_abs,←Real.norm_eq_abs]
  exact h.lip 0 (Nat.zero_le n) _ (inside hx hp) _ (nearby hx hy hq)

theorem spatial (hp : ‖p‖ ≤ r) :
    AnalyticOnNhd ℝ (fun t => Ψ (t,p)) seg := by
  intro y hy
  exact (h.hol _ (inside hy hp)).comp_of_eq
    (show AnalyticAt ℝ (fun u : ℝ => (u,p)) y from analyticAt_id.prod analyticAt_const) rfl

theorem slice (hp : ‖p‖ ≤ r) (hx : x ∈ seg) :
    Bound (fun t => Ψ (t,p)) x n M := by
  intro j _ hj
  have e := h.bound j hj (x,p) (inside hx hp)
  rw [directJet_eq (h.hol _ (inside hx hp)),Real.norm_eq_abs] at e
  exact e

theorem change_jet (hp : ‖p‖ ≤ r) (hq : ‖q‖ ≤ r) (hx : x ∈ seg)
    {j : ℕ} (hj : j ≤ n) :
    |iteratedDeriv j (fun t => Ψ (t,q)) x - iteratedDeriv j (fun t => Ψ (t,p)) x| ≤
      M * ‖q-p‖ := by
  have e := h.lip j hj (x,p) (inside hx hp) (x,q) (inside hx hq)
  rw [directJet_eq (h.hol _ (inside hx hp)),directJet_eq (h.hol _ (inside hx hq)),
    Real.norm_eq_abs] at e
  have eq : ‖(x,q) - (x,p)‖ = ‖q-p‖ := by
    change max ‖x-x‖ ‖q-p‖ = _
    rw [sub_self,norm_zero,max_eq_right (norm_nonneg _)]
  rwa [eq] at e

end Regular

theorem simultaneous [FiniteDimensional ℝ P] {A : Type*} [Fintype A]
    (Ψ : A → ℝ × P → ℝ) (n : ℕ)
    (h : ∀ i, ∀ x ∈ seg, AnalyticAt ℝ (Ψ i) (x,0)) :
    ∃ r M : ℝ, 0 < r ∧ 1 ≤ M ∧ ∀ i, Regular (Ψ i) n r M := by
  have all (s : Finset A) :
      ∃ r M : ℝ, 0 < r ∧ 1 ≤ M ∧ ∀ i ∈ s, Regular (Ψ i) n r M := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,1,zero_lt_one,le_rfl,by simp⟩
    | @insert i s _ ih =>
      obtain ⟨r,M,pos,big,old⟩ := ih
      obtain ⟨t,V,now⟩ := regular n (h i)
      have p := lt_min pos now.pos
      refine ⟨min r t,max M V,p,big.trans (le_max_left _ _),?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|mem
      · exact now.smaller p (min_le_right _ _) (le_max_right _ _)
      exact (old _ mem).smaller p (min_le_left _ _) (le_max_left _ _)
  obtain ⟨r,M,p,b,y⟩ := all Finset.univ
  exact ⟨r,M,p,b,fun i => y i (Finset.mem_univ _)⟩

end CutOverlaps.History.Jet
