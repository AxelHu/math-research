import JointCap.Space

noncomputable section

open MeasureTheory Real Filter Topology
open scoped ENNReal

namespace JointCap

variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

variable {X : Set V} {Q : V →L[ℝ] Y} {F : V → Y}
  {a : Family V} {R n r : ℝ} {y : Y}

/-- A child hits a tube if some continuation belongs to it. -/
def Hit (a : Family V) (X : Set V) (F : V → Y) (y : Y) (r : ℝ) (i : a.I) : Prop :=
  ∃ x ∈ X, a.atPoint i x ∈ Tube X F y r

/-- Possible incidence in a single small tube, tested only at the finite centers. -/
def Adj (a : Family V) (Q : V →L[ℝ] Y) (R n : ℝ) (i j : a.I) : Prop :=
  dist (Q (a.b i)) (Q (a.b j)) ≤ (2 + 2 * R + 2 * R * ‖Q‖) * exp (-n)

/-- Positive charges feasible on every clique, including singletons. -/
structure Admissible (a : Family V) (Q : V →L[ℝ] Y) (R n : ℝ) (c : a.I → ℝ) : Prop where
  pos : ∀ i, 0 < c i
  bound : ∀ s : Finset a.I, (∀ i ∈ s, ∀ j ∈ s, Adj a Q R n i j) → ∑ i ∈ s, c i ≤ 1

theorem center_dist (Q : V →L[ℝ] Y) {i : a.I} (hu : ‖a.U i‖ ≤ 1)
    (ht : n ≤ a.duration i) {x : V} (hx : ‖x‖ ≤ R) :
    dist (Q (a.atPoint i x)) (Q (a.b i)) ≤ ‖Q‖ * (exp (-n) * R) := by
  have h0 : a.atPoint i 0 = a.b i := by simp [Family.atPoint]
  rw [← h0, dist_eq_norm, ← map_sub]
  apply (Q.le_opNorm _).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [← dist_eq_norm]
  apply (Family.dist_step (a := a) (i := i) hu ht).trans
  rw [dist_zero_right]
  exact mul_le_mul_of_nonneg_left hx (exp_pos _).le

theorem projected_hit_dist (h : Near X Q F (exp (-n))) (hr : r ≤ exp (-n))
    (hb : ∀ x ∈ X, ‖x‖ ≤ R) {x z : V} (hx : x ∈ Tube X F y r) (hz : z ∈ Tube X F y r) :
    dist (Q x) (Q z) ≤ 2 * exp (-n) + exp (-n) * (2 * R) := by
  have hF : dist (F x) (F z) ≤ 2 * exp (-n) := by
    have h₁ := Metric.mem_closedBall.mp hx.2
    have h₂ := Metric.mem_closedBall.mp hz.2
    exact (dist_triangle_right _ _ y).trans (by linarith)
  have hd : dist x z ≤ 2 * R := by
    have hm := dist_triangle_right x z (0 : V)
    simp only [dist_zero_right] at hm
    linarith [hb x hx.1, hb z hz.1]
  have hp : dist (F x - F z) (Q x - Q z) ≤ exp (-n) * (2 * R) := by
    rw [dist_eq_norm, ← map_sub]
    exact (h.diff x hx.1 z hz.1).trans (mul_le_mul_of_nonneg_left hd (exp_pos _).le)
  rw [dist_eq_norm, ← dist_zero_right]
  rw [dist_eq_norm, ← dist_zero_right] at hF
  exact (dist_triangle_left _ _ (F x - F z)).trans (by linarith)

theorem hit_adj (h : Near X Q F (exp (-n))) (hr : r ≤ exp (-n))
    (hb : ∀ x ∈ X, ‖x‖ ≤ R) (hu : ∀ i, ‖a.U i‖ ≤ 1) (ht : ∀ i, n ≤ a.duration i)
    {i j : a.I} (hi : Hit a X F y r i) (hj : Hit a X F y r j) : Adj a Q R n i j := by
  obtain ⟨x, hx, hix⟩ := hi
  obtain ⟨z, hz, hjz⟩ := hj
  have h₁ := center_dist (a := a) (i := i) Q (hu i) (ht i) (hb x hx)
  have h₂ := center_dist (a := a) (i := j) Q (hu j) (ht j) (hb z hz)
  have h₃ := projected_hit_dist h hr hb hix hjz
  rw [dist_comm] at h₁
  unfold Adj
  apply (dist_triangle4 _ (Q (a.atPoint i x)) (Q (a.atPoint j z)) _).trans
  linarith

open scoped Classical in
theorem charge {c : a.I → ℝ} (hc : Admissible a Q R n c)
    (h : Near X Q F (exp (-n))) (hr : r ≤ exp (-n))
    (hb : ∀ x ∈ X, ‖x‖ ≤ R) (hu : ∀ i, ‖a.U i‖ ≤ 1) (ht : ∀ i, n ≤ a.duration i) :
    ∑ i ∈ Finset.univ.filter (Hit a X F y r), c i ≤ 1 := by
  apply hc.bound
  intro i hi j hj
  exact hit_adj h hr hb hu ht (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2

end JointCap
