import CutOverlaps.PastTariff

/-! Pointwise exact dimension of one fixed invariant quotient
is used at a deterministic reading depth below the mean clock. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter
open scoped Classical
namespace CutOverlaps.Dictionary.Past
open Transfer Packet Components
variable {A K : Type*} [Fintype K] [Fintype A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A] (p : Process A)
    {s : A → RatioMark K} {c : A → Space K}
    (r : ClockRange s) (norm : Layout.normalized s c)
open Phase
variable (u : Space K) {a d : ℕ} {β : ℝ}
open Topology

def depthAt (τ : ℝ) (a : ℕ) := ⌊τ*a⌋₊

theorem depth_rate {τ : ℝ} (hp : 0 < τ) :
    Tendsto (fun a : ℕ => (depthAt τ a:ℝ) / a) atTop (𝓝 τ) := by
  have tiny : Tendsto (fun a : ℕ => 1/(a:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have lower := (tendsto_const_nhds (x := τ)).sub tiny
  rw [sub_zero] at lower
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lower tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with a ha
    have p : 0 < (a:ℝ) := by exact_mod_cast ha
    rw [le_div_iff₀ p,sub_mul,div_mul_cancel₀ _ p.ne']
    exact sub_le_iff_le_add.mpr (Nat.lt_floor_add_one _).le
  filter_upwards [eventually_gt_atTop 0] with a ha
  rw [div_le_iff₀ (show 0 < (a:ℝ) by exact_mod_cast ha)]
  exact Nat.floor_le (by positivity)

def lightEvent (a d : ℕ) (β : ℝ) :=
  {x | light p r norm u d β (block 0 a x)}

theorem event_meas (a d : ℕ) (β : ℝ) :
    MeasurableSet (lightEvent p r norm u a d β) :=
  prefix_measurable _

theorem light_limit {τ D : ℝ} (pos : 0 < τ) (low : τ < Natural.chi p s)
    (exactDim : Ball.Exact (p.law.map (sight r norm u)) D) (margin : β < D) :
    Tendsto (fun a => p.law.real (lightEvent p r norm u a (depthAt τ a) β))
      atTop (𝓝 1) := by
  have big : Tendsto (depthAt τ) atTop atTop := by
    refine tendsto_atTop.2 fun j => ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop ((j:ℝ)/τ))] with a ha
    exact Nat.le_floor (((div_le_iff₀ pos).mp ha).trans_eq (mul_comm _ _))
  have dp : 0 < diameter K := by
    unfold diameter
    have h := extent_nn K
    positivity
  have events : ∀ᵐ x ∂p.law, ∀ᶠ a in atTop,
      x ∉ (lightEvent p r norm u a (depthAt τ a) β)ᶜ := by
    filter_upwards [Natural.clock_limit r p,radius_info p.law _ (visible r norm u) exactDim dp]
      with x hx hr
    filter_upwards [hx.eventually_const_lt low,eventually_gt_atTop 0,
      big.eventually (hr.eventually_const_lt margin),big.eventually (eventually_gt_atTop 0)]
      with a ha pa b pb
    apply not_not.mpr
    refine ⟨?_,x,rfl,?_⟩
    · unfold Natural.L
      rw [multiply_depends s _ (read_extend _)]
      have e := (lt_div_iff₀ (show 0 < (a:ℝ) by exact_mod_cast pa)).mp ha
      exact Nat.floor_le_of_le e.le
    have e := (lt_div_iff₀ (show 0 < (depthAt τ a:ℝ) by exact_mod_cast pb)).mp b
    rcases (measureReal_nonneg (μ := p.law.map (sight r norm u))
      (s := Metric.ball (sight r norm u x) (diameter K * period (depthAt τ a)))).eq_or_lt with h|h
    · exact h.symm.le.trans (tolerance_pos _).le
    apply (Ball.order h (tolerance_pos _)).mp
    rw [Angles.bits_tolerance]
    exact e.le
  have t := rare_events p.law (fun a => (event_meas p r norm u a _ β).compl) events
  have lim := (tendsto_const_nhds (x := (1:ℝ))).sub t
  rw [sub_zero] at lim
  apply lim.congr
  intro a
  rw [probReal_compl_eq_one_sub (event_meas _ _ _ _ _ _ _),sub_sub_cancel]

end CutOverlaps.Dictionary.Past
