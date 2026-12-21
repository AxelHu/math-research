import CutOverlaps.QuotientNarrow

/-! Static code at the invariant quotient. The same code serves
all nearby readings and all terminal radii. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter
open scoped Classical RealInnerProductSpace Function
namespace CutOverlaps.Dictionary.Past.Quotient
open Transfer Packet Components Phase Dynamic
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    (r : ClockRange s) (norm : Layout.normalized s c)
    {Q B : Endo K}
open Finset
variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    (p : Process A) (hp : p.Positive) {a d : ℕ}

def ticket (Q : Endo K) (d : ℕ) (t : ℝ) (w : Word A a) :=
  bits (wordProb p w) + 2 - if bright r norm p Q d t w then t else 0

include hp
theorem ticket_narrow {T : Finset (Word A a)}
    (h : narrow r norm Q d T) (t : ℝ) :
    ∑ w ∈ T, tolerance (ticket r norm p Q d t w) ≤ 1 := by
  let L (w : Word A a) := bright r norm p Q d t w
  have all : ∑ w ∈ T, wordProb p w ≤ 1 := by
    rw [mass_words]
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have low : ∑ w ∈ T, (if L w then wordProb p w else 0) ≤ tolerance t := by
    rw [←sum_filter]
    exact bright_total r norm p h t
  calc
    _ ≤ ∑ w ∈ T, (wordProb p w/4 + (if L w then wordProb p w else 0) / tolerance t / 4) := by
      refine sum_le_sum fun w _ => ?_
      unfold ticket
      rw [priced p hp]
      have n : 0 ≤ wordProb p w := measureReal_nonneg
      change wordProb p w / tolerance (if L w then t else 0) / 4 ≤ _
      split
      · linarith only [n]
      rw [show tolerance 0 = 1 by simp [tolerance],div_one,zero_div,zero_div,add_zero]
    _ ≤ 1 := by
      rw [sum_add_distrib,←sum_div,←sum_div,←sum_div]
      linarith only [all,(div_le_one (tolerance_pos t)).mpr low]

theorem ticket_nonneg (cpt : ‖Q‖ ≤ 1) (d : ℕ) (t : ℝ) (w : Word A a) :
    0 ≤ ticket r norm p Q d t w := by
  have h := ticket_narrow r norm p hp (one_list r norm a d w cpt) t
  rw [sum_singleton] at h
  simpa only [Angles.bits_tolerance] using bits_nonneg (tolerance_pos _).le h

omit hp

theorem shadow_meas (Q : Endo K) : Measurable (shadow r norm Q) :=
  Q.continuous.measurable.comp (Natural.measurable r norm)

open Topology
theorem bright_limit {τ D β : ℝ} (pos : 0 < τ) (low : τ < Natural.chi p s)
    (exactDim : Ball.Exact (p.law.map (shadow r norm Q)) D) (margin : β < D) :
    Tendsto (fun a => p.law.real (prefixEvent
      (bright (a := a) r norm p Q (depthAt τ a) (β*depthAt τ a)))) atTop (𝓝 1) := by
  let E (n : ℕ) := prefixEvent (bright (a := n) r norm p Q (depthAt τ n) (β*depthAt τ n))
  have me (n) : MeasurableSet (E n) := prefix_measurable _
  have big := depth_large pos
  have events : ∀ᵐ x ∂p.law, ∀ᶠ n in atTop, x ∉ (E n)ᶜ := by
    filter_upwards [Natural.clock_limit r p,
      radius_info p.law _ (shadow_meas r norm Q) exactDim (show (0:ℝ) < 9 by norm_num)]
      with x hx hr
    filter_upwards [hx.eventually_const_lt low,eventually_gt_atTop 0,
      big.eventually (hr.eventually_const_lt margin),big.eventually (eventually_gt_atTop 0)]
      with n hn pn b pb
    apply not_not.mpr
    refine ⟨?_,x,rfl,?_⟩
    · rw [time_same (s := s) (read_extend _)]
      have e := (lt_div_iff₀ (show 0 < (n:ℝ) by exact_mod_cast pn)).mp hn
      exact Nat.floor_le_of_le e.le
    rw [local_map _ _ (shadow_meas r norm Q)]
    have e := (lt_div_iff₀ (show 0 < (depthAt τ n:ℝ) by exact_mod_cast pb)).mp b
    rcases (measureReal_nonneg (μ := p.law.map (shadow r norm Q))
      (s := Metric.ball (shadow r norm Q x) (9 * period (depthAt τ n)))).eq_or_lt with h|h
    · exact h.symm.le.trans (tolerance_pos _).le
    apply (Ball.order h (tolerance_pos _)).mp
    rw [Angles.bits_tolerance]
    exact e.le
  have v := rare_events p.law (fun n => (me n).compl) events
  have lim := (tendsto_const_nhds (x := (1:ℝ))).sub v
  rw [sub_zero] at lim
  apply lim.congr
  intro n
  rw [probReal_compl_eq_one_sub (me n),sub_sub_cancel]

end CutOverlaps.Dictionary.Past.Quotient
