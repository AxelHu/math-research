import CutOverlaps.ClockPacketTune

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
open Filter Cells Angles Dictionary TestGeometry
namespace DistinctPressure.PacketGain.Clock

open Components Phase Pressure Pressure.Interval History.Cylinder
open scoped Classical

variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ}
    {K : Set unitInterval} {q : Source K} {r : Original G q}
    {f g : σ} {s h m d : ℕ} {x y : ℝ}

variable {R U A C N J H a b c : ℕ} {B η θ ρ τ : ℝ}


theorem Smooth.enlarged {D : Distortion.Data G.map Line.segment} {B' : ℝ}
    (s : Smooth D B) (p : B ≤ B') : Smooth D B' := by
  refine ⟨s.1.trans p,fun U => ?_⟩
  obtain ⟨V,h⟩ := s.2 U
  exact ⟨V,h.enlarge p⟩

theorem setup (D : Distortion.Data G.map Line.segment)
    (an : ∀ i, AnalyticOnNhd ℝ (G.map i) Line.segment)
    (moves : ¬ ∃ x ∈ unitInterval, G.map f x = x ∧ G.map g x = x)
    (U H : ℕ) :
    ∃ x ∈ Line.segment, G.map g x = x ∧ ∃ (d : ℕ) (B : ℝ), Smooth D B ∧
    ∀ᶠ n : ℕ in atTop, ∀ l t : ℕ, 0 < t → l ≤ 2*U*t →
      Accurate G (nodes G f x d) B (t*n) (H*l*n) := by
  obtain ⟨x,hx,fixed,inj⟩ := sampling an moves
  obtain ⟨d,_,test⟩ := History.Cylinder.interpolation G an (H*(2*U))
  obtain ⟨K,_,valid⟩ := test (nodes G f x d) (inj d) (fun _ => line_maps _ hx)
  obtain ⟨L,lq⟩ := smooth D an
  refine ⟨x,hx,fixed,d,max K L,lq.enlarged (le_max_right _ _),?_⟩
  obtain ⟨m,ok⟩ := eventually_atTop.mp valid
  filter_upwards [eventually_ge_atTop m] with n size
  intro l t pt limit A B P len v bound
  have end' : v ≤ H*(2*U)*(t*n) := by
    rw [Nat.mul_assoc H,←Nat.mul_assoc (2*U),←Nat.mul_assoc H]
    exact bound.trans (Nat.mul_le_mul_right n (Nat.mul_le_mul_left H limit))
  have sub : m ≤ t*n := size.trans (Nat.le_mul_of_pos_left n pt)
  have e := ok _ sub A B P len (period v) (tolerance_anti (by exact_mod_cast end'))
  intro F good
  obtain ⟨s,h⟩ := e good
  have grow := mul_le_mul_of_nonneg_right (le_max_left K L) (period_pos v).le
  exact ⟨fun p hp => (s p hp).trans grow, fun p hp q hq =>
    (h p hp q hq).trans (mul_le_mul_of_nonneg_right grow (abs_nonneg _))⟩

end DistinctPressure.PacketGain.Clock
