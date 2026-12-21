import CutOverlaps.InverseRoom

/-! Lifting through a word in reverse order. A return means that
the actual map V⁻¹U is defined and continuous on the whole inner
domain and differs from the inclusion by at most the tolerance. -/

noncomputable section
open MobiusOverlaps.Cuts
open scoped NNReal
namespace CutOverlaps.Components

variable {A X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {f : A → Action X} {g : Extension f Y} {D : ℕ}

theorem Room.lift (h : Room g D) (n : ℕ) (x : Path A) (u : X) (z : Y)
    (small : dist z ((multiply g.outer n x).map (g.incl u)) ≤ tolerance (D*n:ℕ)) :
    ∃ w, (multiply g.outer n x).map w = z ∧
      dist w (g.incl u) ≤ (2:ℝ)^(D*n) * dist z ((multiply g.outer n x).map (g.incl u)) := by
  induction n generalizing u with
  | zero => exact ⟨z,rfl,by rw [Nat.mul_zero,pow_zero,one_mul]; exact le_rfl⟩
  | succ n ih =>
    rw [multiply,Action.product_apply,g.agrees] at small
    have bigger : tolerance (D*(n+1):ℕ) ≤ tolerance (D*n:ℕ) :=
      tolerance_anti (Nat.cast_le.mpr (Nat.mul_le_mul_left _ (Nat.le_succ _)))
    obtain ⟨v,eq,bound⟩ := ih ((f (x n)).map u) (small.trans bigger)
    have near : dist v ((g.outer (x n)).map (g.incl u)) ≤ tolerance D := by
      rw [g.agrees]
      apply bound.trans
      refine (mul_le_mul_of_nonneg_left small (by positivity)).trans_eq ?_
      rw [tolerance_cost,Nat.mul_succ,Nat.cast_add,add_sub_cancel_left]
    obtain ⟨w,ew⟩ := h.inside (x n) u v near
    have lower := h.lower (x n) w (g.incl u)
    rw [ew,g.agrees] at lower
    refine ⟨w,?_,?_⟩
    · rw [multiply,Action.product_apply,ew,eq]
    · rw [multiply,Action.product_apply,g.agrees,Nat.mul_succ,add_comm (D*n),pow_add,mul_assoc]
      exact lower.trans (mul_le_mul_of_nonneg_left bound (by positivity))

def Branch (g : Extension f Y) (d : ℕ) (x y : Path A) (δ : ℝ) : Prop :=
  ∃ H : C(X,Y), ∀ u,
    (multiply g.outer d y).map (H u) = (multiply g.outer d x).map (g.incl u) ∧
    dist (H u) (g.incl u) ≤ δ

theorem Room.unique (h : Room g D) (d : ℕ) (x y : Path A) {H J : C(X,Y)}
    (eH : ∀ u, (multiply g.outer d y).map (H u) = (multiply g.outer d x).map (g.incl u))
    (eJ : ∀ u, (multiply g.outer d y).map (J u) = (multiply g.outer d x).map (g.incl u)) :
    H = J := by
  ext u
  exact h.injective d y ((eH u).trans (eJ u).symm)

variable [CompactSpace X] {d : ℕ} {x y : Path A} {δ : ℝ}

theorem Branch.near (a : Branch g d x y δ) (nn : 0 ≤ δ) :
    dist (multiply f d x) (multiply f d y) ≤ δ := by
  obtain ⟨H,k⟩ := a
  apply (Action.sup_le nn).mpr
  intro u
  rw [←g.isometry.dist_eq,←g.word,←g.word,←(k u).1]
  exact ((multiply g.outer d y).contracts _ _).trans (k u).2

theorem Room.branch (h : Room g D)
    (close : dist (multiply f d x) (multiply f d y) ≤ tolerance (D*d:ℕ))
    (bound : (2:ℝ)^(D*d) * dist (multiply f d x) (multiply f d y) ≤ δ) :
    Branch g d x y δ := by
  let F := fun u => (multiply g.outer d x).map (g.incl u)
  have a (u : X) : dist (F u) ((multiply g.outer d y).map (g.incl u)) ≤
      dist (multiply f d x) (multiply f d y) := by
    unfold F
    rw [g.word,g.word,g.isometry.dist_eq]
    exact Action.at_le _ _ _
  choose H inv loss using fun u => h.lift d y u (F u) ((a u).trans close)
  have lipschitz : LipschitzWith (⟨(2:ℝ)^(D*d),by positivity⟩ : ℝ≥0) H := by
    apply LipschitzWith.of_dist_le_mul
    intro u v
    have s := h.word_lower d y (H u) (H v)
    rw [inv,inv] at s
    apply s.trans
    exact mul_le_mul_of_nonneg_left
      (((multiply g.outer d x).contracts _ _).trans_eq (g.isometry.dist_eq u v)) (by positivity)
  refine ⟨⟨H,lipschitz.continuous⟩,fun u => ⟨inv u,?_⟩⟩
  exact (loss u).trans ((mul_le_mul_of_nonneg_left (a u) (by positivity)).trans bound)

end CutOverlaps.Components
