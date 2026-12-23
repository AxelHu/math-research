import CutOverlaps.PlaceSelectFieldSpectral
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Field.Instances

noncomputable section
open Set Filter
open scoped Classical
namespace CutOverlaps.PlaceSelect.FieldTools

open UniformSpace

theorem transport_value {R K : Type} [CommRing R] [IsDomain R] [Countable R]
    [Field K] (a : AbsoluteValue K ℝ) (ultra : IsNonarchimedean a) (big : ∃ x, 1 < a x)
    (u : R →+* ℂ) (v : R →+* K) (hu : Function.Injective u) (hv : Function.Injective v) :
    ∃ b : AbsoluteValue ℂ ℝ, IsNonarchimedean b ∧ ∀ x, b (u x) = a (v x) := by
  letI : NormedField K := a.toNormedField
  obtain ⟨x,h⟩ := big
  letI : NontriviallyNormedField (Completion K) :=
    { (inferInstance : NormedField (Completion K)) with
      non_trivial := ⟨(x : Completion K),by rw [Completion.norm_coe]; exact h⟩ }
  letI : IsUltrametricDist (Completion K) := by
    apply IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
    intro y z
    induction y, z using Completion.induction_on₂ with
    | hp => apply isClosed_le <;> fun_prop
    | ih y z =>
      rw [← Completion.coe_add,Completion.norm_coe,Completion.norm_coe,Completion.norm_coe]
      exact ultra y z
  let j : K →+* Completion K := Completion.coeRingHom
  obtain ⟨b,nz,eq⟩ := transport u (j.comp v) hu (j.injective.comp hv)
  exact ⟨b,nz,fun r => (eq r).trans (Completion.norm_coe (v r))⟩

end CutOverlaps.PlaceSelect.FieldTools
