module

public import OrderedTransfer.Results

@[expose] public section

/-!
# Full-support reference laws and the varying-floor property
-/

noncomputable section
namespace OrderedPhases.Power.Transfer

open Residues Fibers

variable {X J D E : Type} [Fintype X] [Fintype J] [Nonempty X]
  (L : J → X → D) (ν : Law X) {η θ : ℝ}

theorem finite_reference [Fintype D] [DecidableEq D] [DecidableEq J]
    (he : 0 < η) (hm : ∀ x, η ≤ ν.mass x)
    (ht : 0 < θ) (hu : θ ≤ 1) (href : OnLaw L ν θ) : Scales L := by
  obtain ⟨z⟩ := ‹Nonempty X›
  have he' := (hm z).trans (mass_le _ _)
  have hd := add_pos_of_nonneg_of_pos (costFactor_nonneg L) ht
  refine ⟨θ * η / (costFactor L + θ), div_pos (mul_pos ht he) hd,
    (div_le_one hd).mpr ((mul_le_of_le_one_right ht.le he').trans
      (le_add_of_nonneg_left (costFactor_nonneg L))), ?_⟩
  intro I _ _ μ q τ h₀ h
  have h₁ (i : I) (x : X) : τ i * ν.mass x ≤ (μ i).mass x :=
    (mul_le_of_le_one_right (h₀ i) (mass_le _ _)).trans (h i x)
  have h₂ (i : I) (x : X) : η * (μ i).mass x ≤ ν.mass x :=
    (mul_le_of_le_one_right he.le (mass_le _ _)).trans (hm x)
  have hw (i : I) : τ i * η ≤ 1 :=
    (mul_le_of_le_one_right (h₀ i) he').trans ((h i z).trans (mass_le _ _))
  have H := weighted L ν q μ τ (fun _ => η) ht hu href h₀ (fun _ => he.le)
    h₁ h₂ zero_lt_one hw
  refine ⟨lower _ _ _, ?_⟩
  simpa only [mul_one, div_mul_eq_mul_div, mul_assoc, mul_comm η] using H

omit [Nonempty X] in
theorem recode {R : J → X → E} (f : Recodes L R) (g : Recodes R L)
    (href : OnLaw L ν θ) : OnLaw R ν θ := by
  intro I _ _ q
  have hv (i : I) : value L ν (q i) = value R ν (q i) :=
    le_antisymm (g.value_le _ _) (f.value_le _ _)
  refine ((f.strings I).value_le _ _).trans ?_
  change joint L (fun _ => ν) q ≤ _
  simpa only [hv] using href I q

omit [Nonempty X] in
theorem return_scales {R : J → X → E} (f : Recodes L R) (g : Recodes R L)
    (hs : Scales R) : Scales L := by
  obtain ⟨c, hc, hc', h⟩ := hs
  refine ⟨c, hc, hc', ?_⟩
  intro I _ _ μ q τ h₀ hm
  have hv (i : I) : value L (μ i) (q i) = value R (μ i) (q i) :=
    le_antisymm (g.value_le _ _) (f.value_le _ _)
  have hj : joint L μ q = joint R μ q :=
    le_antisymm ((g.strings I).value_le _ _) ((f.strings I).value_le _ _)
  simpa only [hv, hj] using h I μ q τ h₀ hm

theorem of_reference (he : 0 < η) (hm : ∀ x, η ≤ ν.mass x)
    (ht : 0 < θ) (hu : θ ≤ 1) (href : OnLaw L ν θ) : Scales L := by
  classical
  cases isEmpty_or_nonempty D with
  | inl h =>
    let : Fintype D := Fintype.ofIsEmpty
    exact finite_reference L ν he hm ht hu href
  | inr h =>
    obtain ⟨R, f, g⟩ := finite_alphabet L
    exact return_scales L f g
      (finite_reference R ν he hm ht hu (recode L ν f g href))

theorem reference_iff (he : 0 < η) (hm : ∀ x, η ≤ ν.mass x) :
    Scales L ↔ ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ OnLaw L ν t := by
  constructor
  · rintro ⟨c, hc, hc', h⟩
    obtain ⟨z⟩ := ‹Nonempty X›
    exact ⟨c*η, mul_pos hc he, (mul_le_of_le_one_right hc.le ((hm z).trans (mass_le _ _))).trans hc',
      fun I _ _ q => (h I (fun _ => ν) q (fun _ => η) (fun _ => he.le) (fun _ => hm)).2⟩
  rintro ⟨t, ht, hu, hp⟩
  exact of_reference L ν he hm ht hu hp

theorem scales_of_lifts [DecidableEq X] [DecidableEq D] (hl : Lifts L) : Scales L := by
  have he : 0 < 1 / (Fintype.card X : ℝ) := by positivity
  exact (reference_iff L (flatLaw X) he (fun _ => le_rfl)).mpr
    (reference L (flatLaw X) (uniform_any hl he) (fun _ => le_rfl))

end OrderedPhases.Power.Transfer
