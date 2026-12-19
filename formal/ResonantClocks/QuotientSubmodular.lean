import ResonantClocks.AnalyticClosure
import ResonantClocks.ClassQuotients

/-! Submodularity passes from label entropy to actual quotient costs.
In particular the least optimizer can also be chosen for the original
quotient formula, without first picking a countable list. -/
noncomputable section
namespace ResonantClocks.LabelTests
open Module

variable {Y : Type*} [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ Y]
    {H : Set (Y →ₗ[ℝ] Y)} {h : Submodule ℝ Y → ℝ}
    {Z : Type*} [AddCommGroup Z] [Module ℝ Z]

theorem dimension_modular (V W : Submodule ℝ Y) :
    (finrank ℝ ↥(V ⊓ W) : ℝ) + finrank ℝ ↥(V ⊔ W) = finrank ℝ V + finrank ℝ W := by
  rw [add_comm]
  exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq V W

theorem quotient_submodular {q : Submodule ℝ Y → ℝ} (hq : QuotientPrices H q h)
    (hs : submodular H h) : submodular H q := by
  intro V W hv hw
  obtain ⟨A,ha,hva,he,_⟩ := hq V hv
  obtain ⟨B,hb,hwb,hf,_⟩ := hq W hw
  obtain ⟨_,_,_,_,hi⟩ := hq _ (stable_inf H hv hw)
  obtain ⟨_,_,_,_,hu⟩ := hq _ (stable_sup H hv hw)
  have h1 := hi _ (stable_inf H ha hb) (inf_le_inf hva hwb)
  have h2 := hu _ (stable_sup H ha hb) (sup_le_sup hva hwb)
  linarith only [h1,h2,he,hf,dimension_modular V W,dimension_modular A B,hs A B ha hb]

open Filter PadicOverlap

variable {J : Type*} [Fintype J] [DecidableEq J] {F : J → Type*} [∀ j, AddCommGroup (F j)]
    [∀ j, Module ℝ (F j)] [∀ j, FiniteDimensional ℝ (F j)]
    (G : ∀ j, Subgroup (F j ≃ₗ[ℝ] F j)) {W X : J → ℕ → Type*} [∀ j n, Fintype (W j n)]
    (B : ∀ j n, W j n → X j n → F j)
    (μ : ∀ j n, Law (W j n)) (time : J → ℕ → ℝ)
    {q a : ∀ j, Submodule ℝ (F j) → ℝ}

theorem submodular_class_quotient (hl : ClassRates G B μ time a)
    (ht : ∀ᶠ n in atTop, ∀ j, 0 ≤ time j n) (hq : Nested G q a) :
    submodular (operators G) (sumPrice q) :=
  quotient_submodular (class_quotients G hq)
    (price_submodular (operators G) (embedded B) μ time (class_prices G B μ time a hl) ht)

end ResonantClocks.LabelTests
