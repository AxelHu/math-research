import CutOverlaps.PlaceSelectLensPolar

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Lens
open DistinctPressure DistinctPressure.PacketGain Probe
open Cells Decision Angles

variable {Γ Y Z : Type*} [MeasurableSpace Γ] [MeasurableSingletonClass Γ] [Fintype Γ]
  [MeasurableSpace Y] {D C : ℝ} {N B : ℕ}

def coordinates (D : ℝ) (z : ℂ) (b : Bool) : ℝ :=
  cond b (if D = 2 then z.arg else 0) (radial z)

theorem cell (f : Γ → ℂ) (g : Γ) :
    (polar D N f).atPoint g = tile (coordinates D ∘ f) N g := by
  ext h
  unfold polar
  by_cases two : D = 2
  · rw [if_pos two]
    change ((fun _ : Unit => digit N 0 (radial (f h))) =
        (fun _ : Unit => digit N 0 (radial (f g))) ∧
      (fun _ : Unit => digit N 0 (f h).arg) = (fun _ : Unit => digit N 0 (f g).arg)) ↔ _
    simp only [tile,mem_setOf_eq,funext_iff,Bool.forall_bool,Function.comp_apply,
      coordinates,two,if_true,cond_true,cond_false,forall_const]
  rw [if_neg two]
  change ((fun _ : Unit => digit N 0 (radial (f h))) =
        (fun _ : Unit => digit N 0 (radial (f g)))) ↔ _
  simp only [tile,mem_setOf_eq,funext_iff,Bool.forall_bool,Function.comp_apply,
    coordinates,if_neg two,cond_true,cond_false,forall_const,and_true]

theorem chart {z w : ℂ} {T E δ : ℝ} (pc : 0 ≤ C) (pt : 0 < T)
    (one : T ≤ C*‖z‖) (two : T ≤ C*‖w‖)
    (close : ‖z-w‖ ≤ E*T*δ) (same : side z = side w) (b : Bool) :
    |coordinates D z b - coordinates D w b| ≤ 4*C*E*δ := by
  have nn := div_nonneg pc pt.le
  have high : 1 ≤ C/T*‖z‖ := by rw [div_mul_eq_mul_div,le_div_iff₀ pt,one_mul]; exact one
  have low : 1 ≤ C/T*‖w‖ := by rw [div_mul_eq_mul_div,le_div_iff₀ pt,one_mul]; exact two
  have bound : 4*(C/T)*‖z-w‖ ≤ 4*C*E*δ :=
    (mul_le_mul_of_nonneg_left close (by positivity : 0 ≤ 4*(C/T))).trans_eq (by field_simp)
  cases b
  · exact (radial_lipschitz nn high low).trans ((by
      gcongr; norm_num : 2*(C/T)*‖z-w‖ ≤ 4*(C/T)*‖z-w‖).trans bound)
  by_cases h : D = 2
  · simpa only [coordinates,h,if_true,cond_true] using (arg_lipschitz nn high same).trans bound
  simpa only [coordinates,if_neg h,cond_true,sub_self,abs_zero] using
    (show 0 ≤ 4*C*E*δ from (show 0 ≤ 4*(C/T)*‖z-w‖ by positivity).trans bound)

theorem cover (D : ℝ) (f : Γ → ℂ) (Q : Set Γ) (hits : Γ → Z → Prop) (tags : Finset Z)
    (all : ∀ g ∈ Q, ∃ a ∈ tags, hits g a)
    (near : ∀ g ∈ Q, ∀ h ∈ Q, ∀ a, hits g a → hits h a → side (f g) = side (f h) →
      ∀ b, |coordinates D (f g) b - coordinates D (f h) b| ≤ B*period N) :
    ∃ L : Finset (Set Γ), L.card ≤ tags.card * (2*(2*B+1)^2) ∧
      ∀ g ∈ Q, (polar D N f).atPoint g ∈ L := by
  have per (a : Z) : ∃ U : Finset (Set Γ), U.card ≤ 2*(2*B+1)^2 ∧
      ∀ g ∈ Q, hits g a → (polar D N f).atPoint g ∈ U := by
    obtain ⟨U,size,incl⟩ := chart_cover (coordinates D ∘ f) (side ∘ f) N B
      {x | x ∈ Q ∧ hits x a} (fun g hg h hh => near g hg.1 h hh.1 a hg.2 hh.2)
    refine ⟨U,by simpa [boxes] using size,?_⟩
    intro g hg hit
    rw [cell]
    exact incl g ⟨hg,hit⟩
  choose U bound incl using per
  refine ⟨tags.biUnion U,?_,?_⟩
  · exact Finset.card_biUnion_le.trans ((Finset.sum_le_sum
      (fun a _ => bound a)).trans_eq (by simp))
  intro g hg
  obtain ⟨a,tag,hit⟩ := all g hg
  exact Finset.mem_biUnion.mpr ⟨a,tag,incl a g hg hit⟩

end Lens

end CutOverlaps.History.Sets
