import CutOverlaps.HistoryGuardNeutral
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm

/-! The restriction imposed at a node of the tree is uniform
over all future thinnings. At a finite leaf the actual complex
norm eliminates every nonzero normalized collision. -/
noncomputable section
open Set Filter Topology RealMultipliers MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Guard
variable {A : Type*} {q : Sim.Frame A} {Ω K : Set ℂ} {s : ℝ}
    {u w z : List A} {i j n : ℕ}

abbrev physical := NormedField.toAbsoluteValue ℂ

namespace Series
variable [Fintype A] [Nonempty A] (r : Series q s)

theorem narrow {S : Set ℂ} (cut : Places.Narrow S) (z : List A) :
    ∃ k : ℕ, ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ᶠ i in atTop,
      ∀ E ⊆ r.W i, E.Nonempty → (r.bundle t z i).fits S E →
        ∃ H ⊆ E, H.Nonempty ∧ (r.bundle t z i).fits ∅ H ∧
          (E.card : ℝ) ≤ ((r.n i:ℝ)+1)^k * H.card := by
  induction cut with
  | @finite S fin =>
    have finite : Set.Finite (S \ {0}) := fin.diff
    have here : (0:ℂ) ∈ (S \ {0})ᶜ := fun h => h.2 rfl
    obtain ⟨B,pos,small⟩ := Metric.mem_nhds_iff.mp (finite.isClosed.isOpen_compl.mem_nhds here)
    have live : ∃ a, physical (q.a a) ≠ 1 :=
      ⟨Classical.arbitrary A,(q.size _).2.ne⟩
    refine ⟨0,?_⟩
    filter_upwards [active physical r live z _ (half_pos pos)] with t h
    filter_upwards [h] with i hi
    intro E sub ne room
    refine ⟨E,Finset.Subset.refl _,ne,?_,by simp⟩
    intro w hw u hu bad hit
    have b : (r.bundle t z i).gap w u ∈ Metric.ball 0 B := by
      rw [Metric.mem_ball,dist_zero_right]
      exact lt_of_le_of_lt (hi w (sub hw) u (sub hu) hit) (by linarith)
    exact (small b ⟨room w hw u hu bad hit,(r.bundle t z i).gap_ne (sub hw) (sub hu) bad⟩).elim
  | cut v kind _ ih =>
    obtain ⟨B,step⟩ := choose_bound v r kind z
    obtain ⟨k,done⟩ := ih B
    refine ⟨3+k,?_⟩
    filter_upwards [step,done] with t est last
    filter_upwards [est,last] with i pass finish
    intro E sub ne room
    obtain ⟨V,inside,nv,fit,pay⟩ := pass E sub ne
    obtain ⟨H,inc,nh,goal,cost⟩ := finish V (inside.trans sub) nv
      (fun w hw u hu bad hit =>
        ⟨room _ (inside hw) _ (inside hu) bad hit,fit _ hw _ hu bad hit⟩)
    refine ⟨H,inc.trans inside,nh,goal,pay.trans ?_⟩
    rw [pow_add,mul_assoc]
    exact mul_le_mul_of_nonneg_left cost (by positivity)

end Series

end CutOverlaps.History.Sets.Guard
