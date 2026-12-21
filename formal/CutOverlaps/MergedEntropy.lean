import CutOverlaps.MergedScore

/-! A positive amount is lost from the spelling entropy at
every depth, uniformly in that depth. The exceptional event
is charged against one cylinder, without a rate for the cuts. -/

noncomputable section
open Set MobiusOverlaps.Cuts
open MeasureTheory hiding cylinder
namespace CutOverlaps.PairReader
open Cells

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    [Nonempty A] {a : ℕ} {u v : Word A a} (p : Process A)

theorem uniform_cost (hp : p.Positive) (ne : u ≠ v) :
    ∃ c : ℝ, 0 < c ∧ ∀ b : ℕ, c ≤ entropy p.law univ (words A (b+a)) (label u v b) := by
  let U := cylinder 0 u
  have pos : 0 < p.law.real U / 2 := half_pos (p.cylinder_pos hp u)
  obtain ⟨κ,live,E,_,mE,_,small,_,_,supply⟩ :=
    Continuations.all_prefixes p hp a zero_lt_one pos
  have m := (cylinder_measurable 0 u).diff mE
  have size : p.law.real U / 2 ≤ p.law.real (U \ E) := by
    have cover : U ⊆ (U \ E) ∪ E := by tauto_set
    have bound := (measureReal_mono (μ := p.law) cover).trans (measureReal_union_le _ _)
    linarith only [small,bound]
  refine ⟨_,mul_pos pos (gain_pos live),?_⟩
  intro b
  let V := shift (b:ℤ) ⁻¹' (U \ E)
  have mV : MeasurableSet V := (measurable_shift _) m
  have gt : p.law.real U / 2 ≤ p.law.real V :=
    size.trans_eq (p.shift_measure m (b:ℤ)).symm
  let X := words A (b+a)
  let R := label u v b
  have le : V.indicator (fun _ => gain κ) ≤ᵐ[p.law] score p.law univ X R := by
    filter_upwards [score_nonnegative p.law X R] with x nn
    by_cases h : x ∈ V
    · rw [indicator_of_mem h]
      have ends : x ∈ shift (b:ℤ) ⁻¹' U := h.1
      rw [show U = cylinder 0 u from rfl,Continuations.cylinder_pull] at ends
      exact score_bound p hp ne live ends (supply x b h.2)
    rw [indicator_of_notMem h]
    exact nn
  have cost := integral_mono_ae ((integrable_const _).indicator mV)
    (score_integrable p.law univ X R) le
  rw [integral_indicator mV,setIntegral_const,smul_eq_mul] at cost
  rw [entropy,setIntegral_univ]
  exact (mul_le_mul_of_nonneg_right gt (gain_pos live).le).trans cost

end CutOverlaps.PairReader
