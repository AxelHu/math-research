import ResonantClocks.LeastKernel

/-! An extra observation causes zero rank increase on a subspace
exactly when it vanishes along the restricted kernel. -/
noncomputable section
namespace ResonantClocks.LabelTests
open Module

variable {Y : Type*} [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ Y]
    {H : Set (Y →ₗ[ℝ] Y)} {h : Submodule ℝ Y → ℝ}
    {Z : Type*} [AddCommGroup Z] [Module ℝ Z]

variable {T : Type*} [AddCommGroup T] [Module ℝ T]

theorem joint_rank (P : Y →ₗ[ℝ] Z) (L : Y →ₗ[ℝ] T) (U : Submodule ℝ Y) :
    finrank ℝ (U.map P) ≤ finrank ℝ (U.map (P.prod L)) ∧
      (finrank ℝ (U.map (P.prod L)) = finrank ℝ (U.map P) ↔ U ⊓ P.ker ≤ L.ker) := by
  let K := (P.domRestrict U).ker
  let N := ((P.prod L).domRestrict U).ker
  have hkn : N ≤ K := by
    intro y hy
    change y.val ∈ (P.prod L).ker at hy
    rw [LinearMap.ker_prod] at hy
    exact hy.1
  have hb := Submodule.finrank_mono hkn
  have hp := (P.domRestrict U).finrank_range_add_finrank_ker
  have hj := ((P.prod L).domRestrict U).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict] at hp hj
  change finrank ℝ (U.map P) + finrank ℝ K = finrank ℝ U at hp
  change finrank ℝ (U.map (P.prod L)) + finrank ℝ N = finrank ℝ U at hj
  refine ⟨by omega,?_,?_⟩
  · intro he y hy
    have eq : N = K := Submodule.eq_of_le_of_finrank_eq hkn (by omega)
    have hm : (⟨y,hy.1⟩ : U) ∈ K := hy.2
    rw [← eq] at hm
    change y ∈ (P.prod L).ker at hm
    rw [LinearMap.ker_prod] at hm
    exact hm.2
  · intro hu
    have hle : K ≤ N := by
      intro y hy
      change y.val ∈ (P.prod L).ker
      rw [LinearMap.ker_prod]
      exact ⟨hy,hu ⟨y.property,hy⟩⟩
    have hh := Submodule.finrank_mono hle
    omega

omit [FiniteDimensional ℝ Y] in
theorem unchanged {f g : Submodule ℝ Y → ℝ} {d e : ℝ}
    (ha : attains H (fun V => f V + h V) d)
    (hb : attains H (fun V => g V + h V) e)
    {U : Submodule ℝ Y} (hc : leastKernel H (fun V => f V + h V) d U)
    (hle : ∀ V, f V ≤ g V) (hdown : ∀ V, U ≤ V → g V = f V → g U = f U) :
    e = d ↔ g U = f U := by
  obtain ⟨⟨V,hV,he⟩,hmin⟩ := hb
  have hv := ha.2 V hV
  have hs := hle V
  have ht := hmin U hc.1
  constructor
  · intro eq
    exact hdown V (hc.2.2 V hV (by linarith only [hv,he,eq,hs])) (by linarith only [hv,he,eq,hs])
  · intro hg
    linarith only [hv,he,hs,hg,ht,hc.2.1]

theorem joint_price (P : Y →ₗ[ℝ] Z) (L : Y →ₗ[ℝ] T) {d e : ℝ}
    (ha : attains H (fun V => (finrank ℝ (V.map P) : ℝ) + h V) d)
    (hb : attains H (fun V => (finrank ℝ (V.map (P.prod L)) : ℝ) + h V) e)
    {U : Submodule ℝ Y} (hc : leastKernel H (fun V => (finrank ℝ (V.map P) : ℝ) + h V) d U) :
    e = d ↔ U ⊓ P.ker ≤ L.ker := by
  rw [unchanged ha hb hc (fun V => Nat.cast_le.mpr (joint_rank P L V).1) ?_]
  · rw [Nat.cast_inj]
    exact (joint_rank P L U).2
  intro V hUV he
  have hv := (joint_rank P L V).2.mp (Nat.cast_injective (R := ℝ) he)
  exact congrArg (Nat.cast : ℕ → ℝ) ((joint_rank P L U).2.mpr
    ((inf_le_inf hUV le_rfl).trans hv))

end ResonantClocks.LabelTests
