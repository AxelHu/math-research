import JointCap.Stop

noncomputable section

open MeasureTheory Real Filter Topology
open scoped ENNReal

namespace JointCap

variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

namespace Family

def Preserves (a : Family V) (X : Set V) : Prop :=
  ∀ i, Set.MapsTo (a.atPoint i) X X

theorem Preserves.bind {a : Family V} {X : Set V} (ha : a.Preserves X)
    {c : a.I → Family V} (hc : ∀ i, (c i).Preserves X) : (a.bind c).Preserves X := by
  rintro ⟨i,j⟩ x hx
  rw [atPoint_bind]
  exact ha i (hc i j hx)

theorem First.preserves {a b : Family V} {t : ℝ} {X : Set V} (h : First a t b)
    (ha : a.Preserves X) : b.Preserves X := by
  induction h with
  | halt ht =>
    intro i x hx
    simpa [atPoint, unit] using hx
  | step ht c h ih => exact ha.bind ih

theorem First.pos {a b : Family V} {t : ℝ} (h : First a t b)
    (ha : ∀ i, 0 < a.p i) : ∀ j, 0 < b.p j := by
  induction h with
  | halt ht => exact fun _ => zero_lt_one
  | step ht c h ih =>
    rintro ⟨i,j⟩
    exact mul_pos (ha i) (ih i j)

end Family

structure Near (X : Set V) (P : V →L[ℝ] Y) (F : V → Y) (η : ℝ) : Prop where
  cont : ContinuousOn F X
  diff : ∀ x ∈ X, ∀ y ∈ X, ‖F x - F y - P (x - y)‖ ≤ η * dist x y

variable {X : Set V} {P Q : V →L[ℝ] Y} {F : V → Y} {η δ : ℝ}

theorem Near.relax (h : Near X P F η) (hd : η + dist P Q ≤ δ) : Near X Q F δ where
  cont := h.cont
  diff := by
    intro x hx y hy
    have hd' : ‖(P - Q) (x - y)‖ ≤ dist P Q * dist x y := by
      rw [dist_eq_norm, dist_eq_norm]
      exact (P - Q).le_opNorm _
    have he : F x - F y - Q (x - y) =
        F x - F y - P (x - y) + (P - Q) (x - y) := by
      simp only [ContinuousLinearMap.sub_apply]
      abel
    rw [he]
    exact (norm_add_le _ _).trans ((add_le_add (h.diff x hx y hy) hd').trans
       (by rw [← add_mul]; exact mul_le_mul_of_nonneg_right hd dist_nonneg))

theorem near_linear (X : Set V) (P : V →L[ℝ] Y) : Near X P P 0 where
  cont := P.continuous.continuousOn
  diff := by simp [map_sub]

def Tube (X : Set V) (F : V → Y) (y : Y) (r : ℝ) := X ∩ F ⁻¹' Metric.closedBall y r

theorem Near.compact_tube (h : Near X P F η) (hx : IsCompact X) (y : Y) (r : ℝ) :
    IsCompact (Tube X F y r) :=
  hx.of_isClosed_subset (h.cont.preimage_isClosed_of_isClosed hx.isClosed
    Metric.isClosed_closedBall) Set.inter_subset_left

def Pull (a : Family V) (i : a.I) (F : V → Y) (x : V) : Y :=
  exp (a.duration i) • F (a.atPoint i x)

theorem Near.pull (h : Near X P F η) (heta : 0 ≤ η)
    {a : Family V} (hi : a.Preserves X) (i : a.I) (hu : ‖a.U i‖ ≤ 1) :
    Near X (P.comp (a.U i)) (Pull a i F) η where
  cont := by
    have hh : Continuous (a.atPoint i) :=
      ((a.U i).continuous.const_smul _).add continuous_const
    exact continuousOn_const.smul (h.cont.comp hh.continuousOn (hi i))
  diff := by
    intro x hx y hy
    have he : a.atPoint i x - a.atPoint i y =
        exp (-a.duration i) • a.U i (x - y) := by
      simp [Family.atPoint, map_sub, smul_sub]
    have hg : Pull a i F x - Pull a i F y - P.comp (a.U i) (x - y) =
        exp (a.duration i) •
          (F (a.atPoint i x) - F (a.atPoint i y) - P (a.atPoint i x - a.atPoint i y)) := by
      rw [he, map_smul, smul_sub, smul_sub, smul_smul, ← exp_add, add_neg_cancel, exp_zero,
        one_smul]
      rfl
    have hb := (h.diff _ (hi i hx) _ (hi i hy)).trans
      (mul_le_mul_of_nonneg_left (Family.dist_step (a := a) (i := i) hu le_rfl) heta)
    rw [hg, norm_smul, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    apply (mul_le_mul_of_nonneg_left hb (exp_pos (a.duration i)).le).trans
    rw [mul_left_comm (exp (a.duration i)) η, ← mul_assoc (exp _) (exp _), ← exp_add,
      add_neg_cancel, exp_zero, one_mul]

end JointCap
