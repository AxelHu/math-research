import ChainOptima.Positive.Compact

/-! When two normalized laws differ, the total mass and any separating
evaluation give injective coordinates in dimension at most two.
Compactness of the mass-one section follows even without assuming
in advance that the parameterization is injective. -/

noncomputable section
namespace ChainOptima.Positive.Family

open SharpChain SharpChain.Sample MeasureTheory Module
open scoped Classical

variable {E α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace α] [PartialOrder α] (C : Family E α) {p : E}

def total := C.mass Set.univ
def unit := {p ∈ C.cone | C.total p = 1}

theorem total_nonneg (hp : p ∈ C.cone) : 0 ≤ C.total p := by
  rw [total,C.eval hp]
  exact measureReal_nonneg

theorem mass_at_zero (hp : p ∈ C.cone) (ht : C.total p = 0) (S : Set α) :
    C.mass S p = 0 := by
  rw [C.eval hp]
  rw [total,C.eval hp] at ht
  exact le_antisymm ((measureReal_mono (Set.subset_univ S)).trans_eq ht) measureReal_nonneg

theorem normalized (hp : p ∈ C.cone) (ht : 0 < C.total p) :
    (C.total p)⁻¹ • p ∈ C.unit := by
  refine ⟨C.scale (inv_pos.mpr ht).le hp,?_⟩
  rw [map_smul,smul_eq_mul,inv_mul_cancel₀ ht.ne']

variable [FiniteDimensional ℝ E]

theorem separates (hd : finrank ℝ E ≤ 2) {x y : E} (hx : x ∈ C.unit)
    (hy : y ∈ C.unit) {S : Set α} (hne : C.mass S x ≠ C.mass S y) :
    ∀ p q, C.total p = C.total q → C.mass S p = C.mass S q → p = q := by
  let A := LinearMap.ker C.total
  let B := A ⊓ LinearMap.ker (C.mass S)
  have ha : A < ⊤ := by
    refine lt_of_le_of_ne le_top fun he => ?_
    have hm : x ∈ A := by rw [he]; exact Submodule.mem_top
    exact one_ne_zero (hx.2.symm.trans hm)
  have hb : B < A := by
    refine lt_of_le_of_ne inf_le_left fun he => ?_
    have hm : x-y ∈ A := by
      change C.total (x-y) = 0
      rw [map_sub,hx.2,hy.2,sub_self]
    rw [← he] at hm
    have he' : C.mass S (x-y) = 0 := hm.2
    rw [map_sub] at he'
    exact hne (sub_eq_zero.mp he')
  have hz : B = ⊥ := by
    by_contra h
    have h1 := Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr h)
    have h2 := Submodule.finrank_lt_finrank_of_lt hb
    have h3 := Submodule.finrank_lt_finrank_of_lt ha
    have h4 := (⊤ : Submodule ℝ E).finrank_le
    omega
  intro p q he hg
  have hm : p-q ∈ B := by
    change C.total (p-q) = 0 ∧ C.mass S (p-q) = 0
    rw [map_sub,map_sub,he,hg,sub_self,sub_self]
    exact ⟨rfl,rfl⟩
  rw [hz,Submodule.mem_bot] at hm
  exact sub_eq_zero.mp hm

theorem compact_unit (hcl : IsClosed C.cone)
    (hpos : ∀ q ∈ C.cone, q ≠ 0 → 0 < C.total q) : IsCompact C.unit := by
  let K := Metric.sphere (0:E) 1 ∩ C.cone
  have hk : IsCompact K := (isCompact_sphere (0:E) 1).inter_right hcl
  have hp (q : E) (hq : q ∈ K) : 0 < C.total q :=
    hpos q hq.2 (fun hh => by have ht := hq.1; simp [hh] at ht)
  let f := fun q : E => (C.total q)⁻¹ • q
  have hc : ContinuousOn f K :=
    (C.total.continuous_of_finiteDimensional.continuousOn.inv₀
      (fun q hq => (hp q hq).ne')).smul continuousOn_id
  have he : f '' K = C.unit := by
    apply Set.Subset.antisymm
    · rintro _ ⟨q,hq,rfl⟩
      exact C.normalized hq.2 (hp q hq)
    intro q hq
    have hn : q ≠ 0 := by
      intro hh
      have he := hq.2
      rw [hh,map_zero] at he
      exact zero_ne_one he
    have hu := norm_pos_iff.mpr hn
    refine ⟨‖q‖⁻¹ • q,⟨?_,C.scale (inv_pos.mpr hu).le hq.1⟩,?_⟩
    · rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hu),inv_mul_cancel₀ hu.ne']
    unfold f
    rw [map_smul,hq.2,smul_eq_mul,mul_one,smul_smul,inv_inv,mul_inv_cancel₀ hu.ne',one_smul]
  rw [← he]
  exact hk.image_of_continuousOn hc

end ChainOptima.Positive.Family
