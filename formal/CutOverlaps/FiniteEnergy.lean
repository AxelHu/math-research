import CutOverlaps.Price

/-!
# Resampling with a positive full-exterior posterior

Local contexts increase to the exterior. Each admissible stride
preserves the law and reveals all the local contexts before the
successive centers. No ergodicity or quantitative mixing assumption
enters the estimate.
-/

noncomputable section
open MeasureTheory Filter
namespace CutOverlaps

variable {Ω α : Type*} {e m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → α}

lemma cells_le {Y : Type*} [Countable Y] {Z : Ω → Y} {m : MeasurableSpace Ω}
    (h : ∀ y, MeasurableSet[m] {x | Z x = y}) : cells Z ≤ m := by
  letI : MeasurableSpace Y := ⊤
  letI : MeasurableSpace Ω := m
  have tz : Measurable Z := measurable_to_countable fun y => h (Z y)
  exact measurable_iff_comap_le.mp tz

theorem finite_energy_resampling [Fintype α] [DecidableEq α]
    {β : ℕ → Type*} [∀ n, Fintype (β n)] {V : ∀ n, Ω → β n}
    {T : ℕ → Ω → Ω} {m : ℕ → MeasurableSpace Ω}
    (pres : ∀ n, MeasurePreserving (T n) μ μ)
    (view : ∀ n, View (m n) e m₀ (T n) X (V n))
    (mono : Monotone (fun n => cells (V n))) (ex : (⨆ n, cells (V n)) = e)
    (positive : ∀ᵐ x ∂μ, ∀ a, 0 < μ[letter X a | e] x)
    {q : α → ℝ} (pos : ∀ a, 0 < q a) (qs : ∑ a, q a = 1)
    {ε r : ℝ} (he : 0 < ε) (nr : 0 ≤ r) (sr : r < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
      ∃ G : Set Ω, MeasurableSet G ∧ μ.real Gᶜ < ε ∧
        AllTests μ (T n) X (V n) G q r c := by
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
  refine ⟨c,hc,?_⟩
  filter_upwards [late,late_cost (K := K) cost small bad] with n floor error
  have bound (x : Ω) (hx : x ∉ B) (a : α) : 2*(d/2)*q a ≤ L n (V n x) a := by
    rw [show 2*(d/2)=d by ring]
    exact (mul_le_of_le_one_right hd.le (hq.le a)).trans (floor x hx a)
  obtain ⟨G,mg,exceptional,test⟩ :=
    (view n).resampling (pres n) (fun v => (valid n v).1)
      (fun v => (valid n v).2) hq.1 hq.2 hl sl hk big hc
      (by positivity : 0 ≤ d/2) ht hu mb bound
  exact ⟨G,mg,exceptional.trans_lt error,test⟩

end CutOverlaps
