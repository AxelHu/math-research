module

public import OrderedTranslation.Approximation

@[expose] public section

/-!
# The exact image in a central layer

A function with values in layer r+1 is attained by a universal
derived word precisely when it takes values in the derived part of
the layer, depends on finitely many evaluations, is homogeneous of
degree r+1 and has zero differences of order r+2. The test at scalar
zero incorporates the basepoint condition. The finite-dependence
condition disappears when the input group is finite.
-/

namespace OrderedPhases.Translation

open Calculus

variable {X : Type*} [AddGroup X] {p r : ℕ} {F K : Functions X p}

def Homogeneous (r : ℕ) (F : Functions X p) : Prop :=
  ∀ (t : ZMod p) ℓ, trunc _ (r+1) (F (scale t ℓ)) =
    trunc _ (r+1) ((F ℓ) ^ (t.val ^ (r+1)))

theorem deep_congr (hd : Deep r F)
    (he : ∀ ℓ, trunc _ (r+1) (F ℓ) = trunc _ (r+1) (K ℓ)) : Deep r K := by
  intro ℓ
  have hg : K ℓ * (F ℓ)⁻¹ ∈ lowerCentralSeries _ (r+1) := by
    rw [← trunc_one,map_mul,map_inv,he,mul_inv_cancel]
  exact ((lowerCentralSeries _ r).mul_mem_cancel_right (Subgroup.inv_mem _ (hd ℓ))).mp
    (lowerCentralSeries_antitone (Nat.le_succ r) hg)

theorem dependence_congr (hf : FiniteDependence r F)
    (he : ∀ ℓ, trunc _ (r+1) (F ℓ) = trunc _ (r+1) (K ℓ)) : FiniteDependence r K := by
  obtain ⟨S,hS⟩ := hf
  exact ⟨S,fun ℓ k h => (he ℓ).symm.trans ((hS ℓ k h).trans (he k))⟩

theorem homogeneous_congr (hf : Homogeneous r F)
    (he : ∀ ℓ, trunc _ (r+1) (F ℓ) = trunc _ (r+1) (K ℓ)) : Homogeneous r K := by
  intro t ℓ
  rw [← he,hf,map_pow,map_pow,he]

variable [Fact p.Prime]

theorem homogeneous_word (hd : Deep r F) (hc : F ∈ ⁅universal X p,universal X p⁆) :
    Homogeneous r F := by
  intro t ℓ
  have hu := (universal X p).commutator_le_self hc
  by_cases ht : t = 0
  · rw [ht,show scale 0 ℓ = 0 by ext; simp [scale],universal_zero hu]
    simp
  let s := Units.mk0 t ht
  exact (congrArg (trunc _ (r+1)) (undilate hu s ℓ).symm).trans
    (dilation_layer (hd ℓ) (universal_derived hc ℓ) s)

theorem homogeneous_invariant (hd : Deep r F) (hn : Derived F) (hf : Homogeneous r F) :
    Invariant r F := by
  intro t ℓ
  have he := (hf t ℓ).trans (dilation_layer (hd ℓ) (hn ℓ) t).symm
  have ha := dilation_congr he (↑t⁻¹)
  rw [dilation_comp,Units.inv_mul,dilation_one] at ha
  exact ha

/-- All input groups are allowed. No closure, approximation or basis
hypothesis on F occurs in the right-hand side. -/
theorem layer_image_iff (hd : Deep r F) :
    (∃ C ∈ ⁅universal X p,universal X p⁆, ∀ ℓ,
      trunc _ (r+1) (F ℓ) = trunc _ (r+1) (C ℓ)) ↔
    (∀ ℓ, ∃ g ∈ ⁅N (ZMod p),N (ZMod p)⁆,
      trunc _ (r+1) (F ℓ) = trunc _ (r+1) g) ∧
    FiniteDependence r F ∧ Homogeneous r F ∧
    ∀ js, List.length js = r+2 → Deep (r+1) (walk (addStep _) js F) := by
  classical
  constructor
  · rintro ⟨C,hC,he⟩
    have hb := universal_le ((universal X p).commutator_le_self hC)
    have hr := fun ℓ => (he ℓ).symm
    refine ⟨fun ℓ => ⟨C ℓ,universal_derived hC ℓ,he ℓ⟩,
      dependence_congr (band_dependence _ hb) hr,
      homogeneous_congr (homogeneous_word (deep_congr hd he) hC) hr,?_⟩
    intro js hj
    exact bound_congr (bound_weight r (band_weight hb)) hr js (by omega)
  rintro ⟨hn,hs,hh,hb⟩
  choose g hg he using hn
  let A : Functions X p := fun ℓ => if ℓ = 0 then 1 else g ℓ
  have hnA : Derived A := by
    intro ℓ
    by_cases h : ℓ = 0
    · simp [A,h]
    simpa [A,h] using hg ℓ
  have eq : ∀ ℓ, trunc _ (r+1) (F ℓ) = trunc _ (r+1) (A ℓ) := by
    intro ℓ
    by_cases h : ℓ = 0
    · subst ℓ
      have hz := hh 0 0
      rw [show scale 0 (0 : Dual X p) = 0 by ext; simp [scale]] at hz
      simpa [A] using hz
    simpa [A,h] using he ℓ
  have hdA := deep_congr hd eq
  have hi := homogeneous_invariant hdA hnA (homogeneous_congr hh eq)
  obtain ⟨C,hC,hc⟩ := projected_invariant (projected_finite hdA hnA
    (bound_congr (bound_exact hb) eq) (by simp [A]) (dependence_congr hs eq)) hi
  exact ⟨C,hC,fun ℓ => (eq ℓ).trans (hc ℓ)⟩

theorem finite_layer_image_iff [Fintype X] (hd : Deep r F) :
    (∃ C ∈ ⁅universal X p,universal X p⁆, ∀ ℓ,
      trunc _ (r+1) (F ℓ) = trunc _ (r+1) (C ℓ)) ↔
    (∀ ℓ, ∃ g ∈ ⁅N (ZMod p),N (ZMod p)⁆,
      trunc _ (r+1) (F ℓ) = trunc _ (r+1) g) ∧
    Homogeneous r F ∧
    ∀ js, List.length js = r+2 → Deep (r+1) (walk (addStep _) js F) := by
  have hf : FiniteDependence r F :=
    ⟨Finset.univ,fun ℓ k he => by
      rw [show ℓ = k by ext x; exact he x (Finset.mem_univ _)]⟩
  rw [layer_image_iff hd,and_iff_right hf]

end OrderedPhases.Translation
