import CutOverlaps.HistoryVarTest
import CutOverlaps.PlaceSelectFieldFinal

/-! Each node on the finite arithmetic test tree charges polynomially
many labels. The last test uses the physical absolute value to rule
out a nonzero element of the finite leaf. -/

noncomputable section
open Set Filter Topology
open scoped Classical
namespace CutOverlaps.History.Sets.Variation
open Guard Sim

variable {A : Type*} {q : Frame A} {u w : List A} {i j n : ℕ}

namespace Schedule
variable [Fintype A] (r : Schedule A) (q : Frame A) (v : AbsoluteValue ℂ ℝ)

theorem finite_cost
    (kind : IsNonarchimedean v ∨ ∃ σ : ℂ →+* ℂ, ∀ x, v x = ‖σ x‖) :
    ∃ B : ℝ, r.Test q (fun z => v z ≤ B) := by
  by_cases live : ∃ a, v (q.a a) ≠ 1
  · exact ⟨1,r.active_test q v live zero_lt_one⟩
  push Not at live
  obtain ⟨B,pb,b⟩ := digit v q
  rcases kind with na | ⟨σ,eq⟩
  · refine ⟨B,univ,univ_mem,0,?_⟩
    intro x _
    refine ⟨fun _ => ⟨0,by simp⟩,?_⟩
    intro w _ u _ _ _
    rw [r.neutral q v live,sub_eq_add_neg]
    refine (na _ _).trans (max_le (nonarch v live na pb b w) ?_)
    rw [v.map_neg]
    exact nonarch v live na pb b u
  let good := fun x : Index => ∃ g : ℂ → Color (r.n x.2) 3, ∀ u w : ℂ,
    ‖u‖ ≤ r.n x.2*B → ‖w‖ ≤ r.n x.2*B → g u = g w → dist u w ≤ 2
  have freq : ∀ᶠ x in late, good x :=
    eventually_curry_iff.mpr (Eventually.of_forall fun _ => r.go.eventually (palette B))
  refine ⟨2,_,freq,3,?_⟩
  intro x ok
  obtain ⟨g,near⟩ := show good x from ok
  have size (w) (hw : w ∈ r.W x.2) : ‖σ (shift q w)‖ ≤ (r.n x.2:ℝ)*B := by
    rw [←eq,←r.len x.2 w hw]
    simpa only [mul_one] using translation v (w := w) (H := 1) b
      (fun j _ => (Guard.unit v live (w.take j)).le)
  refine ⟨fun w => g (σ (shift q w)),?_⟩
  intro w hw u hu same _
  rw [r.neutral q v live,eq,map_sub,←dist_eq_norm]
  exact near _ _ (size w hw) (size u hu) same

variable [Nonempty A]

theorem exclude {S : Set ℂ} (cut : Places.Narrow S) :
    r.Test q (fun z => z ∈ S → z = 0) := by
  induction cut with
  | @finite S fin =>
    have finite : Set.Finite (S \ {0}) := fin.diff
    have here : (0:ℂ) ∈ (S \ {0})ᶜ := fun h => h.2 rfl
    obtain ⟨B,pos,small⟩ := Metric.mem_nhds_iff.mp (finite.isClosed.isOpen_compl.mem_nhds here)
    have live : ∃ a, physical (q.a a) ≠ 1 := ⟨Classical.arbitrary A,(q.size _).2.ne⟩
    obtain ⟨G,h,k,test⟩ := r.active_test q physical live (half_pos pos)
    refine ⟨G,h,k,?_⟩
    intro x hx
    obtain ⟨tag,ok⟩ := test x hx
    refine ⟨tag,?_⟩
    intro w hw u hu same hit hz
    have close := ok w hw u hu same hit
    by_contra ne
    have b : r.gap q x w u ∈ Metric.ball 0 B := by
      rw [Metric.mem_ball,dist_zero_right]
      exact lt_of_le_of_lt close (half_lt_self pos)
    exact small b ⟨hz,ne⟩
  | cut v kind _ ih =>
    obtain ⟨B,price⟩ := r.finite_cost q v kind
    exact price.both (ih B) (fun _ le apply hz => apply ⟨hz,le⟩)

theorem separation : r.Test q (fun z => z = 0) := by
  have finite : (data q).Finite :=
    ((finite_range _).union (finite_range _)).union (finite_range _)
  obtain ⟨G,h,k,test⟩ := r.exclude q (Places.closure (data q) finite)
  refine ⟨G,h,k,?_⟩
  intro x hx
  obtain ⟨tag,ok⟩ := test x hx
  exact ⟨tag,fun w hw u hu same hit => ok w hw u hu same hit (r.inside q x w u)⟩

end Schedule

end CutOverlaps.History.Sets.Variation
