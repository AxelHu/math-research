import TerminalDensity.LocalAdd.View

open MeasureTheory Set Filter Topology
noncomputable section
namespace TerminalDensity.LocalAdd

namespace Samples.View
variable {s : Samples} (v : View s)

/-- All positive thresholds are removed only after selecting the
common subsequence. The limiting input is a Borel representative. -/
def incoming (i : ℕ) (x : ℝ) := ⨆ k, v.A i k x

theorem incoming_upper (i k : ℕ) (x : ℝ) : v.A i k x ≤ v.incoming i x :=
  le_ciSup (show BddAbove (range (fun j => v.A i j x)) from
    ⟨1,by rintro _ ⟨j,rfl⟩; exact (v.ha i j).top x⟩) k

theorem incoming_profile (i : ℕ) : Profile (v.incoming i) := by
  refine ⟨Measurable.iSup fun k => (v.ha i k).meas,
    fun x => ((v.ha i 0).nn x).trans (v.incoming_upper i 0 x),?_⟩
  exact fun x => ciSup_le fun k => (v.ha i k).top x

theorem incoming_limit (i : ℕ) :
    ∀ᵐ x : ℝ, Tendsto (fun k => v.A i k x) atTop (𝓝 (v.incoming i x)) := by
  have hm : ∀ᵐ x : ℝ, ∀ k l : ℕ, k ≤ l → v.A i k x ≤ v.A i l x := by
    refine ae_all_iff.mpr fun k => ae_all_iff.mpr fun l => ?_
    by_cases h : k ≤ l
    · exact ((v.pre_track i k).mono (v.pre_track i l)
        (fun _ x => s.pre_order le_rfl h _ x)).mono fun _ hx _ => hx
    exact ae_of_all _ fun _ h' => False.elim (h h')
  filter_upwards [hm] with x hx
  exact tendsto_atTop_ciSup (fun {k l} h => hx k l h)
    ⟨1,by rintro _ ⟨k,rfl⟩; exact (v.ha i k).top x⟩

theorem triad (i : ℕ) : Triad (v.incoming i) (v.B i) v.M :=
  threshold_triad (fun k => (v.incoming_approx i k).some) (v.ha i)
    (v.incoming_profile i) (v.hb i) v.hm v.no_late (v.incoming_limit i)

theorem credits : ∀ᵐ x : ℝ, ∀ i < s.p, v.M x ≤ v.B i x := by
  refine ae_all_iff.mpr fun i => ?_
  by_cases hi : i < s.p
  · exact (v.activity_track.mono (v.post_track i)
      (fun _ x => s.credit hi _ x)).mono fun _ hx _ => hx
  exact ae_of_all _ fun _ hi' => False.elim (hi hi')

theorem ordered : ∀ᵐ x : ℝ, ∀ i j, i ≤ j → v.incoming j x ≤ v.incoming i x := by
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
  by_cases hij : i ≤ j
  · have h : ∀ᵐ x : ℝ, ∀ k, v.A j k x ≤ v.A i k x :=
      ae_all_iff.mpr fun k => (v.pre_track j k).mono (v.pre_track i k)
        (fun _ x => s.pre_order hij le_rfl _ x)
    filter_upwards [h] with x hx
    exact fun _ => ciSup_le fun k => (hx k).trans (v.incoming_upper i k x)
  exact ae_of_all _ fun _ h => False.elim (hij h)

theorem input_sum : ∀ᵐ x : ℝ, s.p * v.X x ≤ rate s.p v.incoming x := by
  have h : ∀ᵐ x : ℝ, ∀ k, s.p * v.X x ≤ rate s.p (fun i => v.A i k) x + cut k := by
    refine ae_all_iff.mpr fun k => ?_
    apply (v.spatial_track.times s.p).mono
      ((Track.total (fun i => v.pre_track i k) s.p).add (Track.fixed (cut k)))
    intro n x
    exact (s.angle_cap _ _).trans (s.pre_sum (v.seq n) k x)
  filter_upwards [h] with x hx
  have hl := tendsto_const_nhds (x := rate s.p v.incoming x) |>.add cut_limit
  rw [add_zero] at hl
  refine ge_of_tendsto' hl fun k => (hx k).trans (add_le_add ?_ le_rfl)
  exact Finset.sum_le_sum fun i _ => v.incoming_upper i k x

theorem output_sum : ∀ᵐ x : ℝ, s.p * v.X x + rate s.p v.B x ≤ (s.p : ℝ) := by
  exact ((v.spatial_track.times s.p).add (Track.total v.post_track s.p)).mono
    (Track.fixed s.p) fun n x => s.rank_sum (v.seq n) x

end Samples.View

end TerminalDensity.LocalAdd
