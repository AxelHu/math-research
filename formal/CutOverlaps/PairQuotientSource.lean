import CutOverlaps.PairQuotientResult
import CutOverlaps.PairQuotientScale
import CutOverlaps.HistorySimExplicit
import CutOverlaps.PairOpenHomotheties

/-! The homothetic projection formula on the original open domain,
for every prescribed real homothety coordinate. R_V counts equal
actions on the actual quotient ℂ/V; no restriction on the span of
the translation vectors is required. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts RealMultipliers
open scoped Classical
namespace CutOverlaps.History.Sim
open Components Dictionary Dictionary.Transfer Module
variable {A : Type*} {Ω : Set ℂ} {φ : A → ℂ → ℂ}

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]

def inducedRate (a : A → ℝ) (b : A → ℂ) (p : Process A) (V : Submodule ℝ ℂ) :=
  rateOf (onQuotient a b V) p

def QuotientConclusion (Ω : Set ℂ) (φ : A → ℂ → ℂ) (a : A → ℝ)
    (b : A → ℂ) (p : Process A) : Prop :=
  (∀ V, Tendsto (fun n : ℕ => entropyOf p (productLabel (onQuotient a b V) n) / n)
    atTop (𝓝 (inducedRate a b p V))) ∧
  inducedRate a b p ⊤ = 0 ∧
  Tendsto (fun n : ℕ => entropyOf p (originalLabel φ Ω n) / n) atTop
    (𝓝 (inducedRate a b p ⊥)) ∧
  ∀ o ∈ Ω,
    (∀ z ∈ Ω, ∀ w, Tendsto (fun n : ℕ => composeMaps φ n w z) atTop
      (𝓝 (codingPoint φ o w))) ∧
    Measurable (codingPoint φ o) ∧ (∀ w, codingPoint φ o w ∈ Ω) ∧
    0 < originalExponent φ o p ∧
    ∃ D : ℝ, Ball.Hausdorff (p.law.map (codingPoint φ o)) D ∧
      IsLeast (range (fun V : Submodule ℝ ℂ =>
        (finrank ℝ V:ℝ) + inducedRate a b p V / originalExponent φ o p)) D

theorem chart_formula (F : OpenFamily Ω φ) {h : ℂ → ℂ}
    (hol : AnalyticOnNhd ℂ h Ω) (inj : InjOn h Ω) (a : A → ℝ) (b : A → ℂ)
    (eq : ∀ i, ∀ z ∈ Ω, h (φ i z) = (a i:ℂ) * h z + b i)
    (p : Process A) (hp : p.Positive) : QuotientConclusion Ω φ a b p := by
  obtain ⟨m,B,pos,real,slopes,scales⟩ := prescribed F hol inj a b eq
  obtain ⟨D,dim,nn,le,lower,V,equal⟩ := m.q.real_dimension real p hp
  have rates (W : Submodule ℝ ℂ) :
      inducedRate a b p W = m.q.quotientRate p (Frame.plane W) :=
    scaled_rate a b m pos slopes scales W p real
  refine ⟨fun _ => rate_limit _ _,?_,?_,?_⟩
  · have plane : Frame.plane ⊤ = ⊤ :=
      by
        apply top_unique
        intro x _
        obtain ⟨z,rfl⟩ := embed.surjective x
        exact ⟨z,Submodule.mem_top,rfl⟩
    rw [rates,plane,m.q.top_rate]
  · rw [rates,Frame.plane,Submodule.map_bot,Frame.quotientRate,m.q.quotient_bot real]
    exact m.entropy F p
  intro o ho
  obtain ⟨lim,meas,inside,positive,_⟩ := m.source F p dim nn le o ho
  refine ⟨lim,meas,inside,positive,D,m.exact F p dim nn le ho,?_⟩
  have cost (W : Submodule ℝ ℂ) :
      (finrank ℝ W:ℝ) + inducedRate a b p W / originalExponent φ o p =
        m.q.cost p (Frame.plane W) := by
    rw [rates,m.exponent F p ho,Frame.cost,Frame.plane,LinearEquiv.finrank_map_eq]
  constructor
  · obtain ⟨W,rfl⟩ := Frame.plane_surjective V
    exact ⟨W,(cost W).trans equal.symm⟩
  rintro _ ⟨W,rfl⟩
  exact (lower _).trans_eq (cost W).symm

def displacement (r : RealModel Ω φ) (i : A) :=
  r.centres i - (r.a i:ℂ)*r.centres i

theorem model_formula (F : OpenFamily Ω φ) (r : RealModel Ω φ) (p : Process A) (hp : p.Positive) :
    QuotientConclusion Ω φ r.a (displacement r) p := by
  refine chart_formula F r.chart.hol r.chart.left.injOn _ _ ?_ p hp
  intro i z hz
  rw [r.action _ _ hz,displacement,RealModel.centres]
  ring

end CutOverlaps.History.Sim
