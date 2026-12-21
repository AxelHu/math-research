import CutOverlaps.CircleBudget

/-! A common compact exterior for a family of contrasts.
The comparison constant is independent of the coefficients
of their defining polynomial equations. -/

noncomputable section
open Set Metric
namespace CutOverlaps.Barrier

variable {I J U : Set ℂ} {A : Type*} [Nonempty A] {g : A → ℂ → ℂ}

def Spread (I V U : Set ℂ) (a : ℕ) : Prop :=
  ∀ n f, Equation n f U → DifferentiableOn ℂ f U →
    ∀ M : ℝ, 0 < M → (∀ z ∈ I, ‖f z‖ ≤ M) →
      ∀ z ∈ V, ‖f z‖ ≤ M * 2^(a * loss n)

theorem exterior (r : Components.RegularSystem g I J)
    (compact : IsCompact I) (conn : IsPreconnected I) (live : I.Nonempty)
    (openU : IsOpen U) (inside : I ⊆ U) (sub : U ⊆ J) :
    ∃ V a, Components.RegularSystem g I V ∧ Spread I V U a := by
  obtain ⟨c,R,_,pr,start,_⟩ := Growth.disk r live
  obtain ⟨δ,pδ,wide⟩ := compact.exists_cthickening_subset_open openU inside
  let t := min R (δ/4)
  have pos : 0 < t := lt_min pr (by positivity)
  have small : 4*t ≤ δ := by linarith only [show t ≤ δ/4 from min_le_right _ _]
  have room (x : ℂ) (hx : x ∈ I) : ball x (4*t) ⊆ U :=
    (ball_subset_ball small).trans
      (ball_subset_closedBall.trans ((closedBall_subset_cthickening hx δ).trans wide))
  obtain ⟨a,all⟩ := uniform compact conn (start (mem_ball_self pr)) pos room
  let V := cthickening (t/2) I
  have cover : V ⊆ thickening t I := cthickening_subset_thickening' pos (half_lt_self pos) I
  have inner : I ⊆ interior V := (self_subset_thickening (half_pos pos) I).trans
    (thickening_subset_interior_cthickening _ _)
  have outer : V ⊆ J := cover.trans ((thickening_subset_cthickening_of_le
    (by linarith only [small,pos] : t ≤ δ) I).trans (wide.trans sub))
  refine ⟨V,a,Growth.restrict r compact.cthickening inner outer,?_⟩
  intro n f eq diff M pm control z hz
  obtain ⟨x,hx,close⟩ := mem_thickening_iff.mp (cover hz)
  exact all x hx n f eq diff M pm
    (fun _ h => control _ (start (ball_subset_ball (min_le_left _ _) h))) z
    (mem_ball.mpr close)

end CutOverlaps.Barrier
