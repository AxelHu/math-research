import PlanarPins.Distance
import PlanarPins.Interval
import PlanarPins.Converse

/-! Finite information tests imply rigidity at every depth on the critical line above one half. -/

noncomputable section
open Set Filter SharpProfiles SpreadProjections PinnedProfiles PairedEntropy IrregularPins Real
open scoped Classical

namespace PlanarPins


def Segments (f X : ℝ → ℝ) :=
  ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → 2*b < 1+a → ∀ e : ℝ, 0 < e →
    ∃ z s i j k l p : ℕ,
      ∃ D : Block (Fin z) (Fin s) (Fin i) (Fin j) (Fin k) (Fin l) (Fin p),
        ∃ N : ℝ, D.AtInterval f X a b N e

theorem Segments.local_bound {f X : ℝ → ℝ} (S : Segments f X)
    (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (hr : 2*b < 1+a) :
    X (1-a)-X (1-b)+L f 1 a b ≤ b-a := by
  by_contra! he
  let e := (X (1-a)-X (1-b)+L f 1 a b-(b-a))/10
  have hp : 0 < e := by unfold e; linarith only [he]
  obtain ⟨_,_,_,_,_,_,_,D,_,h⟩ := S a b ha hab hb hr e hp
  have hh := D.approx h
  unfold e at hh
  linarith only [he,hh]

theorem finite_rigidity {t : ℝ} {f g X : ℝ → ℝ}
    (h : 1/2 < t) (h' : t ≤ 2) (F : Profile 2 t f)
    (G : Profile 2 (source t) g) (Y : Profile 2 0 X)
    (A : Segments f X) (B : Sampled g X) : Shape t f g X :=
  sampled_equality ⟨h,h',F,Y,A.local_bound⟩ G.zero
    (by simpa using G.floor 1 ⟨zero_le_one,le_rfl⟩) B

/-- The grid depth varies freely. Uniform approximation rules out every
moving violation, even on different sides at different sample sizes. -/
theorem no_moving_violation {t e : ℝ} {f g X : ℝ → ℝ}
    (S : Shape t f g X) (f' g' : ℝ → ℝ)
    (hf : ∀ u ∈ Icc (0:ℝ) 1, |f' u-f u| ≤ e)
    (hg : ∀ u ∈ Icc (0:ℝ) 1, |g' u-g u| ≤ e) :
    f' 1 ≤ t+e ∧ g' 1 ≤ source t+e ∧
      ∀ u ∈ Icc (0:ℝ) 1, pinFloor t u-e ≤ f' u ∧ sourceFloor t u-e ≤ g' u := by
  have h₁ := (abs_le.mp (hf 1 ⟨zero_le_one,le_rfl⟩)).2
  have h₂ := (abs_le.mp (hg 1 ⟨zero_le_one,le_rfl⟩)).2
  refine ⟨by linarith only [h₁,S.finalPin],by linarith only [h₂,S.finalSource],?_⟩
  intro u hu
  exact ⟨by linarith only [(abs_le.mp (hf u hu)).1,S.pin u hu],
    by linarith only [(abs_le.mp (hg u hu)).1,S.sourceBound u hu]⟩

end PlanarPins
