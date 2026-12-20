import RealMultipliers.Ratios

/-! An affine coordinate forces equal multipliers under every permutation.
The change of variable is only assumed to be injective and holomorphic. -/
noncomputable section
open Set Filter Topology
namespace RealMultipliers

def AffineCoordinate {ι : Type*} (Ω : Set ℂ) (φ : ι → ℂ → ℂ) : Prop :=
  ∃ h : ℂ → ℂ, AnalyticOnNhd ℂ h Ω ∧ InjOn h Ω ∧
    ∀ i, ∃ a b : ℂ, ∀ z ∈ Ω, h (φ i z) = a * h z + b

variable {ι : Type*} {Ω : Set ℂ} {φ : ι → ℂ → ℂ}

theorem Family.affine_products (F : Family Ω φ) (H : AffineCoordinate Ω φ) :
    ∃ a : ι → ℂ, ∀ (u : List ι), ∀ p ∈ Ω, word φ u p = p →
      deriv (word φ u) p = (u.map a).prod := by
  obtain ⟨h, hh, hi, hr⟩ := H
  choose a b he using hr
  have hl : ∀ i z, z ∈ Ω → deriv h (φ i z) * deriv (φ i) z = a i * deriv h z := by
    intro i z hz
    have hd := ((hh _ ((F.letter i).maps hz)).differentiableAt.hasDerivAt.comp z
      ((F.letter i).hol _ hz).differentiableAt.hasDerivAt)
    have hv := (((hh _ hz).differentiableAt.hasDerivAt).const_mul (a i)).add_const (b i)
    exact hd.unique (hv.congr_of_eventuallyEq
      (show h ∘ φ i =ᶠ[𝓝 z] fun w => a i * h w + b i from
        (F.domain.op.eventually_mem hz).mono fun w hw => he i w hw))
  refine ⟨a, fun u p hp hf => ?_⟩
  have hw : ∀ v : List ι,
      deriv h (word φ v p) * deriv (word φ v) p = (v.map a).prod * deriv h p := by
    intro v
    induction v with
    | nil => simp [word]
    | cons i v ih =>
      have hd := F.append_deriv [i] v hp
      change deriv (word φ (i::v)) p = deriv (φ i) (word φ v p) * deriv (word φ v) p at hd
      rw [hd, word, Function.comp_apply, List.map_cons, List.prod_cons,
        ← mul_assoc, hl _ _ (F.maps v hp), mul_assoc, ih, mul_assoc]
  have hfold := hw u
  rw [hf, mul_comm] at hfold
  exact mul_right_cancel₀ (no_critical F.domain.op hh hi hp) hfold

theorem Family.permuted (F : Family Ω φ) (H : AffineCoordinate Ω φ)
    {u v : List ι} (he : u.Perm v) {x y : ℂ} (hx : x ∈ Ω) (hy : y ∈ Ω)
    (fx : word φ u x = x) (fy : word φ v y = y) :
    deriv (word φ u) x = deriv (word φ v) y := by
  obtain ⟨a, ha⟩ := F.affine_products H
  rw [ha u x hx fx, ha v y hy fy]
  exact (he.map a).prod_eq

end RealMultipliers
