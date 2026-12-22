import CutOverlaps.HistoryAction

/-! Place the standard four disks in the upper arena, keeping the
original real guard and the same pairing of labels. -/
noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps AnalyticOverlaps.Field
open scoped Classical
namespace CutOverlaps.History

variable {ι : Type*} {Ω D L : Set ℂ} {φ : ι → ℂ → ℂ} {R : ℝ}

def liftedRow (p : ℂ) (R : ℝ) : Layout Four.Label where
  center i := p + (Four.row R).center i
  radius := (Four.row R).radius

theorem lifted_room (p : ℂ) (hR : 0 < R) : (liftedRow p R).Room p R 0 := by
  have h := Four.room hR
  have translate (i : Four.Label) (z : ℂ) (hz : z ∈ (liftedRow p R).disk i 0) :
      z-p ∈ (Four.row R).disk i 0 := by
    change dist z (p + (Four.row R).center i) ≤ (Four.row R).radius i + 0 at hz
    rwa [Layout.disk,mem_closedBall,dist_eq_norm,← sub_add_eq_sub_sub,←dist_eq_norm]
  refine ⟨h.pos,?_,?_⟩
  · intro i z hz
    have inBall := mem_ball.mp (h.inside i (translate i z hz))
    rwa [dist_zero_right,←dist_eq_norm] at inBall
  · intro i j ne
    exact disjoint_left.mpr fun z hi hj =>
      disjoint_left.mp (h.apart i j ne) (translate i z hi) (translate j z hj)

theorem Surface.arena_above (ctx : Surface Ω φ D L) (origin : (0:ℂ) ∈ D)
    (all : AllTraces Ω φ) : ∃ p R, Arena Ω φ D L p R := by
  obtain ⟨r,hr,sub⟩ := nhds_basis_closedBall.mem_iff.mp (ctx.inner.mem_nhds origin)
  let t := r/2
  have ht : 0 < t := by unfold t; positivity
  have hold : disk t ⊆ D := by
    intro z hz
    apply sub
    rw [mem_closedBall]
    have size : dist (upper t) 0 = t := by
      rw [dist_zero_right,upper,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,
        Real.norm_eq_abs,abs_of_pos ht]
    have bound := dist_triangle z (upper t) 0
    have h := mem_closedBall.mp hz
    have eq : 2*t=r := by unfold t; ring
    linarith only [bound,size,h,eq,ht]
  refine ⟨upper t,t/8,ctx,by positivity,
    (closedBall_subset_closedBall (by linarith : t/8 ≤ t/4)).trans hold,?_⟩
  exact fun hk paths => ctx.upper_flow all ht hold hk paths

end CutOverlaps.History
