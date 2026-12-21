import CutOverlaps.HorizonBound

/-!
# Exterior resampling from positive posteriors

The rate is chosen before the stride. The same exceptional set works
for all lengths, all legal tests, and all outside conditioning events.
-/

noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace CutOverlaps

private lemma choose_alarm {ε c l K b : ℝ} {err : ℕ → ℝ} (hz : Tendsto err atTop (𝓝 0))
    (hl : l/c < ε/2) (hb : b < ε/8) :
    ∃ u > (0 : ℝ), ∀ᶠ n in atTop, (l+K*(u+err n/u))/c + 4*b < ε := by
  let v (i : ℕ) : ℝ := 1/(i+1:ℝ)
  have tend : Tendsto v atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨i,hi⟩ := (late_cost (K := K) tend hl hb).exists
  refine ⟨v i,by dsimp [v]; positivity,?_⟩
  have t : Tendsto (fun n => (l+K*(v i+err n/v i))/c + 4*b) atTop
      (𝓝 ((l+K*v i)/c + 4*b)) := by
    simpa only [zero_div,add_zero] using
      (((((hz.div_const (v i)).const_add (v i)).const_mul K).const_add l).div_const c).add_const (4*b)
  exact t.eventually_lt_const hi

variable {Ω α : Type*} {e m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → α}

theorem exterior_resampling [Fintype α] [DecidableEq α]
    {β : ℕ → Type*} [∀ n, Fintype (β n)] {V : ∀ n, Ω → β n}
    {T : ℕ → Ω → Ω} {m : ℕ → MeasurableSpace Ω}
    {M : ℕ → ℕ → MeasurableSpace Ω}
    (pres : ∀ n, MeasurePreserving (T n) μ μ)
    (view : ∀ n, Horizons (m n) e m₀ (T n) X (V n) (M n))
    (mono : Monotone (fun n => cells (V n))) (ex : (⨆ n, cells (V n)) = e)
    (positive : ∀ᵐ x ∂μ, ∀ a, 0 < μ[letter X a | e] x)
    {q : α → ℝ} (pos : ∀ a, 0 < q a) (qs : ∑ a, q a = 1)
    {ε r : ℝ} (he : 0 < ε) (nr : 0 ≤ r) (sr : r < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
      ∃ G : Set Ω, MeasurableSet G ∧ μ.real Gᶜ < ε ∧
        OutsideTests μ (T n) X (M n) G q r c := by
  have hx := (view 0).symbol (pres 0).measurable
  have hq : IsRow q := ⟨fun a => (pos a).le,qs⟩
  have sub (n : ℕ) : cells (V n) ≤ m₀ :=
    (cells_le ((view n).visible 0)).trans ((view n).part.trans (view n).full)
  obtain ⟨L,valid,tend,cost⟩ := local_rows (μ := μ) hx hq sub mono ex
  have local_m (n : ℕ) (a : α) : Measurable (fun x => L n (V n x) a) :=
    ((view n).local_row (fun v => L n v a)).mono
      ((view n).part.trans (view n).full) le_rfl
  obtain ⟨d,hd,sd,B,mb,bad,late⟩ :=
    uniform_floor local_m tend positive (show 0 < ε/8 by positivity)
  obtain ⟨c,l,K,hc,hl,sl,hk,big,ht,hu,small⟩ := price pos he hd sd nr sr
  obtain ⟨u,up,late'⟩ := choose_alarm (K := K) cost small bad
  refine ⟨c,hc,?_⟩
  filter_upwards [late,late'] with n floor error
  have bound (x : Ω) (hx : x ∉ B) (a : α) : 2*(d/2)*q a ≤ L n (V n x) a := by
    rw [show 2*(d/2)=d by ring]
    exact (mul_le_of_le_one_right hd.le (hq.le a)).trans (floor x hx a)
  obtain ⟨G,mg,exceptional,test⟩ :=
    (view n).bound (pres n) (valid n) hq hl sl hk up big hc
      (by positivity : 0 ≤ d/2) ht hu mb bound
  exact ⟨G,mg,exceptional.trans_lt error,test⟩

end CutOverlaps
