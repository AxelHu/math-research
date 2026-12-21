import CutOverlaps.RecoverDistance
import CutOverlaps.DecoderPrice
import CutOverlaps.EntropyProfile

/-! Each fixed finite point reading costs at most two bits
after giving a prefix and the observed grid. The precision
offset may depend on the reading and the exponent slack. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Observation
open Cells

variable {A X : Type*} [MeasurableSpace A] [MeasurableSpace X]

theorem moved_mass (Y : Observation (Path A) X) (p : Process A) (n : ℕ)
    {B : Set X} (mB : MeasurableSet B) :
    p.law.real ((Y.moved n).value ⁻¹' B) = (p.law.map Y.value).real B := by
  have eq : (Y.moved n).value ⁻¹' B = shift n ⁻¹' (Y.value ⁻¹' B) := rfl
  rw [eq,measureReal_def,measureReal_def,Measure.map_apply Y.measurable mB,
    ←Measure.map_apply (measurable_shift _) (mB.preimage Y.measurable),p.stationary]

end CutOverlaps.Observation

namespace CutOverlaps.Phase.Presentation
open Cells Components Angles

variable {A 𝕜 K : Type*} [MeasurableSpace A] [RCLike 𝕜]
    {g : A → 𝕜 → 𝕜} {I J Z : Set 𝕜} {r : RegularSystem g I J}
    (s : Presentation r.inner K) [CompactSpace I] [Fintype A] [Nonempty A]
    [MeasurableSingletonClass A] [MeasurableSpace 𝕜] [BorelSpace 𝕜] [Fintype K]
    (d : Distortion.Data g Z) (live : Z.Nonempty) (sub : Z ⊆ I)

include d live sub in
theorem decode_reading (p : Process A) {a : ℝ} (above : s.lyapunov p < a)
    (R : Cells I) :
    ∃ C : ℝ, ∀ n L : ℕ, n*a+C ≤ L →
      entropy p.law univ (Grid.moved ((s.observed s.on_core).read R) n)
        (s.pastCell n L) ≤ 2 := by
  let Y := s.observed s.on_core
  obtain ⟨ε,pos,pay⟩ := two_bits (R.parts.card+1) (Nat.succ_pos _)
  obtain ⟨E,mE,small,δ,tiny,read⟩ := trim_reading (p.law.map Y.value) R pos
  obtain ⟨B,mB,price,C,all⟩ := s.recovery_budget d live sub p above pos tiny
  refine ⟨C,?_⟩
  intro n L budget
  let U := B ∩ (Y.moved n).value ⁻¹' E
  have mU : MeasurableSet U := mB.inter (mE.preimage (Y.moved n).measurable)
  have u : p.law.real Uᶜ ≤ ε+ε := by
    unfold U
    rw [compl_inter,←preimage_compl]
    exact (measureReal_union_le _ _).trans
      (add_le_add price ((Y.moved_mass p n mE.compl).le.trans small))
  have good : ∀ x ∈ U, U ∩ (s.pastCell n L).atPoint x ⊆
      ((Y.moved n).read R).atPoint x := by
    intro x hx y hy
    exact read _ hx.2 _ hy.1.2 (all n L budget x hx.1 y hy.2)
  exact (decoded_price mU (Nat.succ_pos _) (reading_list (Y.moved n) R _) good).trans (pay _ u)

end CutOverlaps.Phase.Presentation
