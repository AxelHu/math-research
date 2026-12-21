import CutOverlaps.CompactActions

/-! Strict decrease of distances, one letter at a time, on
a compact space already gives uniform shrinking over every
long word in a finite alphabet. -/

noncomputable section
open Set Filter MobiusOverlaps.Cuts
namespace CutOverlaps.Components

variable {A X : Type*} [MetricSpace X] [CompactSpace X] {f : A → Action X}

def Shrinking (f : A → Action X) :=
  ∀ a x y, x ≠ y → dist ((f a).map x) ((f a).map y) < dist x y

namespace Shrinking

theorem one (h : Shrinking f) (a : A) {ε : ℝ} (pos : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x y, ε ≤ dist x y →
      dist ((f a).map x) ((f a).map y) + δ ≤ dist x y := by
  let E := {z : X × X | ε ≤ dist z.1 z.2}
  let d := fun z : X × X => dist z.1 z.2 - dist ((f a).map z.1) ((f a).map z.2)
  have closed : IsClosed E := isClosed_le continuous_const (continuous_fst.dist continuous_snd)
  have cont : Continuous d := (continuous_fst.dist continuous_snd).sub
    (((f a).map.continuous.comp continuous_fst).dist ((f a).map.continuous.comp continuous_snd))
  rcases E.eq_empty_or_nonempty with empty|live
  · refine ⟨1,zero_lt_one,?_⟩
    intro x y le
    exact False.elim (show (x,y) ∈ (∅ : Set (X × X)) from empty ▸ (show (x,y) ∈ E from le))
  obtain ⟨z,hz,minimal⟩ := closed.isCompact.exists_isMinOn live cont.continuousOn
  have ne : z.1 ≠ z.2 := dist_pos.mp (pos.trans_le hz)
  refine ⟨d z,sub_pos.mpr (h a _ _ ne),?_⟩
  intro x y le
  exact (le_sub_iff_add_le'.mp (minimal (show (x,y) ∈ E from le)))

variable [Fintype A] [Nonempty A]

theorem common (h : Shrinking f) {ε : ℝ} (pos : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a x y, ε ≤ dist x y →
      dist ((f a).map x) ((f a).map y) + δ ≤ dist x y := by
  choose d p decay using fun a => h.one a pos
  obtain ⟨a,_,minimal⟩ := Finset.univ.exists_min_image d Finset.univ_nonempty
  exact ⟨d a,p a,fun b x y le =>
    (add_le_add le_rfl (minimal b (Finset.mem_univ _))).trans (decay b x y le)⟩

omit [CompactSpace X] [Fintype A] [Nonempty A] in
theorem cumulative {ε δ : ℝ}
    (decay : ∀ a x y, ε ≤ dist x y → dist ((f a).map x) ((f a).map y) + δ ≤ dist x y)
    (n : ℕ) (w : Path A) (x y : X)
    (large : ε ≤ dist ((multiply f n w).map x) ((multiply f n w).map y)) :
    dist ((multiply f n w).map x) ((multiply f n w).map y) + (n:ℝ)*δ ≤ dist x y := by
  induction n generalizing x y with
  | zero =>
    change dist x y + ((0:ℕ):ℝ)*δ ≤ _
    simp
  | succ n ih =>
    rw [multiply,Action.product_apply,Action.product_apply] at large ⊢
    have lower := large.trans ((multiply f n w).contracts _ _)
    have initial := lower.trans ((f (w n)).contracts _ _)
    have tail := ih _ _ large
    rw [Nat.cast_succ,add_mul,one_mul,←add_assoc]
    exact (add_le_add tail le_rfl).trans (decay _ _ _ initial)

theorem uniform (h : Shrinking f) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ w : Path A, ∀ x y,
      dist ((multiply f n w).map x) ((multiply f n w).map y) < ε := by
  obtain ⟨δ,hδ,decay⟩ := h.common pos
  obtain ⟨B,bound⟩ := Metric.isBounded_iff.mp (isCompact_univ (X := X)).isBounded
  obtain ⟨N,large⟩ := exists_nat_gt (B/δ)
  filter_upwards [eventually_ge_atTop N] with n hn
  intro w x y
  by_contra! small
  have step := (cumulative decay n w x y small).trans (bound (mem_univ _) (mem_univ _))
  have above := (div_lt_iff₀ hδ).mp (large.trans_le (Nat.cast_le.mpr hn))
  exact above.not_ge ((le_add_of_nonneg_left dist_nonneg).trans step)

end Shrinking
end CutOverlaps.Components
