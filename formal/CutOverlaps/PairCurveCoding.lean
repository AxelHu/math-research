import CutOverlaps.HistorySourceFormula
import CutOverlaps.HistoryComplexStrict
import CutOverlaps.PlaneSystem

/-! Obtain all elementary coding data from an arbitrary open
family, independently of any dimension or angle assertion. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts RealMultipliers
open scoped Classical
namespace CutOverlaps.Curve
open Components History

variable {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {Ω : Set ℂ} {f : A → ℂ → ℂ}

structure Coding (Ω : Set ℂ) (f : A → ℂ → ℂ) (o : ℂ) where
  K : Set ℂ
  compact : IsCompact K
  sub : K ⊆ Ω
  point : ∀ w, codingPoint f o w ∈ K
  limit : ∀ z ∈ Ω, ∀ w, Tendsto (fun n : ℕ => composeMaps f n w z) atTop
    (𝓝 (codingPoint f o w))
  meas : Measurable (codingPoint f o)
  step : ∀ w, f (w 0) (codingPoint f o (shift 1 w)) = codingPoint f o w
  speed : ∀ p : Process A, Integrable (originalSpeed f o) p.law

theorem coding (F : OpenFamily Ω f) {o : ℂ} (ho : o ∈ Ω) :
    Nonempty (Coding Ω f o) := by
  obtain ⟨K,compact,conn,sub,_,large⟩ := contracting_blocks F
  obtain ⟨L,pos,good⟩ := ((eventually_gt_atTop 0).and large).exists
  have G := blocked_family F pos
  obtain ⟨r,_,_⟩ := Realized.plane compact conn.nonempty F.op sub
    (fun i => (good i).1) (fun i => (good i).2.1) (fun i => (good i).2.2)
    (fun i => (G.letter i).inj) (fun i => (G.letter i).hol.differentiableOn)
  refine ⟨⟨K,compact,sub,coding_mem r F sub pos ho,?_,coding_measurable r F sub pos ho,
    coding_step r F sub pos ho,source_integrable r F sub pos ho compact⟩⟩
  intro z hz w
  rw [grouped_point r F sub pos ho]
  exact grouped_limit r F sub pos hz w

end CutOverlaps.Curve