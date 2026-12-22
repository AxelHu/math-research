import CutOverlaps.HistorySimModel

/-! Recover the actual entropy rate, exponent and dimension on the
original open domain without an extra cap in the conclusion. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sim
open Components Dictionary Dictionary.Transfer
open RealMultipliers
variable {A : Type*} {Ω : Set ℂ} {φ : A → ℂ → ℂ}

namespace Model
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
variable (m : Model Ω φ) (F : OpenFamily Ω φ) (p : Process A) {o : ℂ}

include F

theorem exponent (ho : o ∈ Ω) : originalExponent φ o p = Natural.chi p m.q.marker := by
  obtain ⟨u⟩ := Curve.coding F ho
  obtain ⟨v⟩ := Curve.coding m.family (m.chart.forward ho)
  rw [←Curve.Coding.exponent u F m.family m.chart m.eq v ho,m.q.time]

theorem entropy :
    Tendsto (fun n : ℕ => entropyOf p (originalLabel φ Ω n) / (n : ℝ)) atTop
      (𝓝 (rateOf m.q.letter p)) := by
  rw [Curve.labels F m.chart m.eq]
  apply (rate_limit m.q.letter p).congr'
  filter_upwards with n
  rw [m.q.labels m.family.op m.family.conn.nonempty]

theorem rate : rateOf (domainLetter F) p = rateOf m.q.letter p :=
  tendsto_nhds_unique (domain_rate F p) (m.entropy F p)

theorem exact {D : ℝ} (dim : Ball.Exact (m.q.image p) D) (nn : 0 ≤ D)
    (le : D * Natural.chi p m.q.marker ≤ rateOf m.q.letter p) (ho : o ∈ Ω) :
    Ball.Hausdorff (p.law.map (codingPoint φ o)) D := by
  obtain ⟨_,_,_,_,R,limit,hd⟩ := m.source F p dim nn le o ho
  have id := tendsto_nhds_unique limit (m.entropy F p)
  rw [id,m.exponent F p ho,min_eq_left ((le_div_iff₀ (m.q.chi_pos p)).mpr le)] at hd
  exact hd

end Model
end CutOverlaps.History.Sim
