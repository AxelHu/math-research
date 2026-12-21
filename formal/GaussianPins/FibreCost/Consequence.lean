import GaussianPins.FibreCost.Planar

/-! At every prescribed rational dimension the interval side of
the one-translation pair has nonempty, critical-null slices almost
everywhere in its projected intervals for every recurrent direction.
The assertion concerns Lebesgue measure on the projected line. -/
noncomputable section
namespace FibreCost
open MeasureTheory Measure Metric Set Filter Topology GaussianPins OnePin ExactPins
open scoped ENNReal NNReal

variable {s : ℝ≥0} {M : ℕ} {G : Set Circle} {z : ℂ}

def OnDirections (s : ℝ≥0) (G : Set Circle) (A : Set ℂ) :=
  ∀ v∈G, Critical s A v

theorem lift_switch {B A : Set ℂ → Prop} (hs : 1<s) (h : Switch G z M s B A) :
    Switch G z M s (fun K => B K ∧ OnDirections s G K)
      (fun K => A K ∧ OnDirections s G K) := by
  obtain ⟨r,u,d,e,K,L,μ,ν,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,hK,hL,hp,hb,ha⟩ := h
  exact ⟨r,u,d,e,K,L,μ,ν,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,hK,hL,hp,
    ⟨hb,fun v hv => critical_projection hs hK (hp v hv).1⟩,
    ⟨ha,fun v hv => critical_projection hs hL (hp v hv).2⟩⟩

def PositiveSlices (s : ℝ≥0) (G : Set Circle) (A : Set ℂ) :=
  ∃ c : ℝ, 0<c ∧ ∀ v∈G, ∃ x z : ℝ, c≤z-x ∧ Icc x z ⊆ shadow A v ∧
    ∀ᵐ y ∂(volume.restrict (Icc x z)),
      (A ∩ project v ⁻¹' {y}).Nonempty ∧ μH[(s:ℝ)-1] (A ∩ project v ⁻¹' {y})=0

theorem interval_slices {A : Set ℂ} (hw : FullInterval A) (he : OnDirections s G A) :
    PositiveSlices s G A := by
  obtain ⟨c,hc,hv⟩ := hw
  refine ⟨c,hc,fun v h => ?_⟩
  obtain ⟨x,z,hxz,hi⟩ := hv v
  refine ⟨x,z,hxz,hi,?_⟩
  filter_upwards [ae_restrict_of_ae (he v h),ae_restrict_mem measurableSet_Icc] with y hy hm
  obtain ⟨w,hw,hwy⟩ := hi hm
  exact ⟨⟨w,hw,hwy⟩,hy.1⟩

theorem interval_pair (hs : 1<s) (h : ByInterior G z M s) :
    Switch G z M s (fun K => (∀ v∈G, interior (project v '' K)=∅) ∧ OnDirections s G K)
      (fun L => FullInterval L ∧ OnDirections s G L ∧ PositiveSlices s G L) := by
  obtain ⟨r,u,d,e,K,L,μ,ν,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,hK,hL,hp,hb,ha,he⟩ :=
    lift_switch hs h
  exact ⟨r,u,d,e,K,L,μ,ν,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,hK,hL,hp,hb,ha,he,interval_slices ha he⟩

theorem rational_intervals :
    ∃ G : Set Circle, IsGδ G ∧ Dense G ∧ ∀ p q k : ℕ, q<p → p<2*q → 38≤k →
      ∃ s : ℝ≥0, 1<s ∧ s<2 ∧ (s:ℝ)=(p:ℝ)/q ∧
        Switch G ((⟨3,4⟩:ℂ)^(q*k)) (5^(p*k)) s
          (fun K => (∀ v∈G, interior (project v '' K)=∅) ∧ OnDirections s G K)
          (fun L => FullInterval L ∧ OnDirections s G L ∧ PositiveSlices s G L) := by
  obtain ⟨G,hg,hd,h⟩ := rational_switches
  refine ⟨G,hg,hd,?_⟩
  intro p q k h₁ h₂ hk
  obtain ⟨s,hs,hs',he,hp⟩ := h p q k h₁ h₂ hk
  exact ⟨s,hs,hs',he,interval_pair hs hp.2.2⟩

end FibreCost
