import CutOverlaps.PlaceSelectFieldSpectral
import Mathlib.NumberTheory.Padics.PadicNumbers

noncomputable section
open Set Filter
open scoped Classical
namespace CutOverlaps.PlaceSelect.FieldTools

theorem padic (p : ℕ) (hp : p.Prime) :
    ∃ v : AbsoluteValue ℂ ℝ, IsNonarchimedean v ∧
      ∀ x : ℚ, v (algebraMap ℚ ℂ x) = padicNorm p x := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨v,h,e⟩ := transport (algebraMap ℚ ℂ) (algebraMap ℚ ℚ_[p])
    (algebraMap ℚ ℂ).injective (algebraMap ℚ ℚ_[p]).injective
  exact ⟨v,h,fun x => (e x).trans (Padic.eq_padicNorm x)⟩

end CutOverlaps.PlaceSelect.FieldTools
