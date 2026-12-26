import CutOverlaps.FirstLimit
import CutOverlaps.HistorySetsFormula
import CutOverlaps.HistorySourceWords
import CutOverlaps.MeasureDimension
import CutOverlaps.StepInterval

/-! Full product reports, with the dimensions and the report precision measured in the original coordinates. -/

noncomputable section
open Set Metric Filter Topology Function MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Reporting

open Components TestGeometry

variable {A 𝕜 : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] [NontriviallyNormedField 𝕜]
    {f : A → 𝕜 → 𝕜} {I : Set 𝕜} {p : Process A} {s R d χ : ℝ}

def dimension {X : Type*} [MetricSpace X] [MeasurableSpace X] (μ : Measure X) : ℝ :=
  (Ball.upperDimension μ).toReal

/-- The label is required to be the actual product, including all coincidences. -/
def Report (f : A → 𝕜 → 𝕜) (I : Set 𝕜) (p : Process A)
    (s : ℝ) (δ : ℕ → ℝ) : Prop :=
  ∃ (P : ℕ → Cells (Path A)) (err : ℕ → ℝ), P = originalLabel f I ∧
    Tendsto err atTop (𝓝 0) ∧
    (∀ n, (words A n).refines (P n)) ∧
    (∀ n v w, v ∈ (P n).atPoint w ↔ EqOn (composeMaps f n v) (composeMaps f n w) I) ∧
    (∀ n v w, v ∈ (P n).atPoint w →
      ∀ z ∈ I, ‖composeMaps f n v z - composeMaps f n w z‖ ≤ δ n) ∧
      ∀ n : ℕ, 0 < n → entropyOf p (P n) ≤ (s + err n) * (n:ℝ)

def Both (f : A → 𝕜 → 𝕜) (I : Set 𝕜) (p : Process A) (s : ℝ) : Prop :=
  (∀ C : ℝ, 0 < C → Report f I p s (fun n => tolerance (C * n))) ∧
  (∀ a : ℝ, 0 < a → Report f I p s (fun n => tolerance (2 ^ (a * n))))

omit [NontriviallyNormedField 𝕜] in
theorem product_cells (f : A → 𝕜 → 𝕜) (I : Set 𝕜) (n : ℕ) (v w : Path A) :
    v ∈ (originalLabel f I n).atPoint w ↔ EqOn (composeMaps f n v) (composeMaps f n w) I := by
  change ((fun z : I => composeMaps f n (extend (block 0 n v)) z) =
    fun z : I => composeMaps f n (extend (block 0 n w)) z) ↔ _
  rw [maps_agree f n (read_extend _),maps_agree f n (read_extend _)]
  exact ⟨fun eq x hx => congrFun eq ⟨x,hx⟩,fun eq => funext fun z => eq z.property⟩

theorem report (rate : Tendsto (fun n : ℕ => entropyOf p (originalLabel f I n) / n)
    atTop (𝓝 s)) (δ : ℕ → ℝ) (nonneg : ∀ n, 0 ≤ δ n) : Report f I p s δ := by
  let v := fun n => entropyOf p (originalLabel f I n)
  refine ⟨originalLabel f I,First.excess v s,rfl,?_,?_,product_cells f I,?_,?_⟩
  · have lim := (tendsto_const_nhds (x := (0:ℝ))).max (rate.sub_const s)
    simpa only [sub_self,max_self] using lim
  · intro n w u h
    apply (product_cells f I n u w).mpr
    exact fun _ _ => congrFun (maps_agree f n h) _
  · intro n u w h z hz
    rw [(product_cells f I n u w).mp h hz,sub_self,norm_zero]
    exact nonneg n
  exact fun _ hn => First.excess_bound v s hn

theorem parameters {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
    (dim : Ball.Hausdorff μ (min d (R / χ))) (small : dimension μ < d)
    (pos : 0 < χ) (room : 0 ≤ d)
    (rate : Tendsto (fun n : ℕ => entropyOf p (originalLabel f I n) / n)
      atTop (𝓝 R)) : Both f I p (dimension μ * χ) := by
  have nr : 0 ≤ R := ge_of_tendsto' rate fun n =>
    div_nonneg (Cells.entropy_nonneg p.law MeasurableSet.univ _ _) (Nat.cast_nonneg _)
  have actual : dimension μ = min d (R / χ) := by
    rw [dimension,dim.upper,ENNReal.toReal_ofReal (le_min room (div_nonneg nr pos.le))]
  have value : dimension μ * χ = R := by
    rw [actual] at small
    have less : R / χ < d := (min_lt_iff.mp small).resolve_left (lt_irrefl _)
    rw [actual,min_eq_right less.le,div_mul_cancel₀ _ pos.ne']
  rw [value]
  exact ⟨fun _ _ => report rate _ (fun _ => (tolerance_pos _).le),
    fun _ _ => report rate _ (fun _ => (tolerance_pos _).le)⟩

end CutOverlaps.History.Reporting
end

/-! Reading products on the interval or in the plane, at either requested precision. -/

noncomputable section
open Set Metric Filter Topology Function MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Reporting

open Components TestGeometry

variable {A 𝕜 : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] [NontriviallyNormedField 𝕜]
    {f : A → 𝕜 → 𝕜} {I : Set 𝕜} {p : Process A} {s R d χ : ℝ}

/-- Consequence of the independently proved interval formula. In particular one
may retain the entire product even outside the projective case. -/
theorem interval {g : A → ℝ → ℝ} (h : Line.Interval g)
    (moves : ¬ ∃ x ∈ Line.segment, ∀ i, g i x = x)
    (p : Process A) (hp : p.Positive)
    (small : dimension (p.law.map (Line.point g)) < 1) :
    Both g Line.segment p (dimension (p.law.map (Line.point g)) * Line.exponent g p) := by
  obtain ⟨_,_,pos,R,rate,dim⟩ := h.stationary moves p hp
  exact parameters dim small pos zero_le_one rate

/-- Comparison on a compact subdomain uses the actual equality relation
on that subdomain. The ambient label and the compact label coincide by
analytic continuation. The alphabet may itself be the blocked alphabet. -/
theorem plane {g : A → ℂ → ℂ} {Ω K : Set ℂ} {o : ℂ}
    (h : RealMultipliers.OpenFamily Ω g) (shape : Sets.Shape Ω g d)
    (sub : K ⊆ Ω) (inside : (interior K).Nonempty) (ho : o ∈ Ω)
    (p : Process A) (hp : p.Positive)
    (small : dimension (p.law.map (codingPoint g o)) < d) :
    Both g K p (dimension (p.law.map (codingPoint g o)) * originalExponent g o p) := by
  obtain ⟨_,_,_,pos,R,rate,dim⟩ := shape.source h p hp o ho
  have label : originalLabel g Ω = originalLabel g K := by
    funext n
    apply Cells.ext
    intro w
    ext v
    rw [original_eq,original_eq,domain_core h sub inside]
  rw [label] at rate
  exact parameters dim small pos shape.positive.le rate

end CutOverlaps.History.Reporting
end
