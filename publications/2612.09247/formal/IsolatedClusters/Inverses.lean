import PowerCrust.Analytic3
import SparseMarkers.Dust
import Mathlib.Data.Set.Card

/-!
# Explicit inverses and the size of the planar alphabet

These formulas are global. Each rational function denominator which
depends on a coordinate is one plus a square.
-/

noncomputable section

namespace IsolatedClusters

private theorem left_of_reverse {X : Type*} [MetricSpace X] {f g : X → X} {C : ℝ}
    (h : ∀ x y, dist x y ≤ C * dist (f x) (f y)) (hg : Function.RightInverse g f) :
    Function.LeftInverse g f := by
  intro x
  apply dist_le_zero.mp
  simpa only [hg (f x), dist_self, mul_zero] using h (g (f x)) x

private theorem ne_of_separation {X : Type*} {K : Set X} {f g : X → X}
    (hk : K.Nonempty) (hd : Disjoint (f '' K) (g '' K)) : f ≠ g := by
  obtain ⟨x, hx⟩ := hk
  rintro rfl
  exact Set.disjoint_left.mp hd (Set.mem_image_of_mem _ hx) (Set.mem_image_of_mem _ hx)

namespace Plane

open SparseMarkers

theorem alphabet : maps.ncard = 4 := by
  have hA := ne_of_separation K_ne disjA
  have hB := ne_of_separation K_ne disjB
  have hG (i : ℝ) : A i ≠ G := ne_of_separation K_ne (disjAB i r)
  have hH (i : ℝ) : A i ≠ H := ne_of_separation K_ne (disjAB i (1 / 2))
  have h₀ : A 0 ∉ ({A 1, G, H} : Set (E → E)) := by simp [hA, hG, hH]
  have h₁ : A 1 ∉ ({G, H} : Set (E → E)) := by simp [hG, hH]
  rw [maps, Set.ncard_insert_of_notMem h₀, Set.ncard_insert_of_notMem h₁,
    Set.ncard_pair hB]

def undoA (i : ℝ) (z : E) : E := ((z.1 - (1 - r) * i) / r, z.2 / r ^ 6)

def undoB (c : ℝ) (z : E) : E :=
  let t := (z.2 - d) / γ
  (t + ξ 0, (c - z.1) / γ - φ t)

theorem inverseA (i : ℝ) : Function.LeftInverse (undoA i) (A i) ∧
    Function.RightInverse (undoA i) (A i) ∧ ∀ z, AnalyticAt ℝ (undoA i) z := by
  have hr : Function.RightInverse (undoA i) (A i) := by
    intro z
    apply Prod.ext <;> dsimp [A, undoA, r] <;> ring
  refine ⟨left_of_reverse (A_reverse i) hr, hr, ?_⟩
  intro z
  obtain ⟨hx, hy⟩ := controls z
  exact ((hx.sub (analyticAt_const (v := (1 - r) * i))).div
    (analyticAt_const (v := r)) rp.ne').prod
    (hy.div (analyticAt_const (v := r ^ 6)) (pw 6).ne')

theorem inverseB (c : ℝ) : Function.LeftInverse (undoB c) (B c) ∧
    Function.RightInverse (undoB c) (B c) ∧ ∀ z, AnalyticAt ℝ (undoB c) z := by
  have hr : Function.RightInverse (undoB c) (B c) := by
    intro z
    apply Prod.ext <;> dsimp [B, Q, undoB] <;> rw [add_sub_cancel_right]
    all_goals dsimp [γ, r]
    all_goals ring
  refine ⟨left_of_reverse (B_reverse c) hr, hr, ?_⟩
  intro z
  obtain ⟨hx, hy⟩ := controls z
  have ht := (hy.sub (analyticAt_const (v := d))).div (analyticAt_const (v := γ)) γp.ne'
  have hφ := (ht.pow 3).div ((analyticAt_const (v := (1:ℝ))).add (ht.pow 2))
    (show 1 + ((z.2 - d) / γ) ^ 2 ≠ 0 by positivity)
  exact (ht.add (analyticAt_const (v := ξ 0))).prod
    ((((analyticAt_const (v := c)).sub hx).div (analyticAt_const (v := γ)) γp.ne').sub hφ)

end Plane

namespace Space

open PowerCrust

def undoF (z : E) : E := (z.1 / p ^ 2, z.2.1 / p ^ 8, z.2.2 / p ^ 3)

def undoG (z : E) : E :=
  let t := (p - z.2.1) / p ^ 2
  (t, z.1 / p ^ 2 - φ t, (z.2.2 - p) / p ^ 3)

theorem inverseF : Function.LeftInverse undoF F ∧ Function.RightInverse undoF F ∧
    ∀ z, AnalyticAt ℝ undoF z := by
  have hr : Function.RightInverse undoF F := by
    rintro ⟨x, y, z⟩
    apply Prod.ext
    · dsimp [F, undoF, p]
      ring
    · apply Prod.ext <;> dsimp [F, undoF, p] <;> ring
  refine ⟨left_of_reverse F_reverse hr, hr, ?_⟩
  intro z
  obtain ⟨hx, hy, hz⟩ := analytic_controls z
  exact (hx.div (analyticAt_const (v := p ^ 2)) (pw 2).ne').prod
    ((hy.div (analyticAt_const (v := p ^ 8)) (pw 8).ne').prod
      (hz.div (analyticAt_const (v := p ^ 3)) (pw 3).ne'))

theorem inverseG : Function.LeftInverse undoG G ∧ Function.RightInverse undoG G ∧
    ∀ z, AnalyticAt ℝ undoG z := by
  have hr : Function.RightInverse undoG G := by
    rintro ⟨x, y, z⟩
    apply Prod.ext
    · dsimp [G, Q, undoG, p]
      ring
    · apply Prod.ext <;> dsimp [G, undoG, p] <;> ring
  refine ⟨left_of_reverse G_reverse hr, hr, ?_⟩
  intro z
  obtain ⟨hx, hy, hz⟩ := analytic_controls z
  have ht := ((analyticAt_const (v := p)).sub hy).div (analyticAt_const (v := p ^ 2))
    (pw 2).ne'
  have hφ := (ht.pow 2).div ((analyticAt_const (v := (1:ℝ))).add (ht.pow 2))
    (show 1 + ((p - z.2.1) / p ^ 2) ^ 2 ≠ 0 by positivity)
  exact ht.prod (((hx.div (analyticAt_const (v := p ^ 2)) (pw 2).ne').sub hφ).prod
    ((hz.sub (analyticAt_const (v := p))).div (analyticAt_const (v := p ^ 3)) (pw 3).ne'))

end Space

end IsolatedClusters
