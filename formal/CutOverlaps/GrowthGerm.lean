import CutOverlaps.GrowthReduce

/-! Rational germ data at a single point in the connected
core suffice, even when the original exterior has other
components. -/

noncomputable section
open Set Filter Topology Polynomial
namespace CutOverlaps.Growth
open Components

variable {A : Type*} {g : A → ℂ → ℂ} {I J U : Set ℂ}

def Germs (g : A → ℂ → ℂ) (I : Set ℂ) : Prop :=
  ∃ x ∈ I, ∀ i, ∃ P Q : ℂ[X], (∀ z, P.eval z = 0 → Q.eval z ≠ 0) ∧
    ∃ᶠ z in 𝓝[≠] x, P.eval z = g i z*Q.eval z

theorem Quotients.germs (letters : Quotients g I) (inside : (interior I).Nonempty) :
    Germs g I := by
  obtain ⟨x,hx⟩ := inside
  refine ⟨x,interior_subset hx,fun i => ?_⟩
  obtain ⟨P,Q,no,eq⟩ := letters.reduced ⟨_,interior_subset hx⟩ i
  refine ⟨P,Q,no,?_⟩
  have near : ∀ᶠ y in 𝓝 x, y ∈ I := mem_interior_iff_mem_nhds.mp hx
  exact ((near.mono eq).filter_mono nhdsWithin_le_nhds).frequently

theorem extend (r : RegularSystem g I J) (openU : IsOpen U) (conn : IsPreconnected U)
    (sub : U ⊆ J) (inside : I ⊆ U) (h : Germs g I) : Quotients g U := by
  obtain ⟨x,hx,data⟩ := h
  intro i
  obtain ⟨P,Q,no,frequent⟩ := data i
  have smooth : AnalyticOnNhd ℂ (g i) U := by
    have diff : DifferentiableOn ℂ (g i) U := by
      intro y hy
      obtain ⟨_,_,d⟩ := r.regular i y (sub hy)
      exact d.hasDerivAt.differentiableAt.differentiableWithinAt
    exact diff.analyticOnNhd openU
  have regular (T : ℂ[X]) : AnalyticOnNhd ℂ (fun z => T.eval z) U := by
    have diff : DifferentiableOn ℂ (fun z => T.eval z) U :=
      fun z _ => (T.hasDerivAt z).differentiableAt.differentiableWithinAt
    exact diff.analyticOnNhd openU
  have same := (regular P).eqOn_of_preconnected_of_frequently_eq
    (smooth.mul (regular Q)) conn (inside hx) frequent
  refine ⟨P,Q,fun z hz => ?_⟩
  have value : P.eval z = g i z*Q.eval z := same hz
  have nz : Q.eval z ≠ 0 := by
    intro bad
    exact no z (by rw [value,bad,mul_zero]) bad
  exact ⟨nz,(eq_div_iff nz).mpr value.symm⟩

end CutOverlaps.Growth
