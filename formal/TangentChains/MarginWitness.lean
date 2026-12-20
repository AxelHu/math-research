import TangentChains.ThinCores

/-! A single multiplicative margin yields a domination constant
by testing a finite prefix extending beyond the proposed finite set. -/

noncomputable section
namespace TangentChains.Comb

open ChainOptima.Positive ChainOptima.Obstruction Node
open SharpChain SharpChain.Sample MeasureTheory
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E} {R : E → ℝ}
    {h : E →ₗ[ℝ] ℝ} (b : Comb K R h) (hc : ConeHyp K) (hk : Submodule.span ℝ K = ⊤)

theorem prefix_bound_of_margin {L : ℝ} (hL : 1 < L)
    {F : Finset Node} {p : E} (hp : p ∈ K) (hm : ChainOptima.Margin F L (b.law p))
    {i j : ℕ} (hi : spine i ∉ F) (hij : i ≤ j) :
    ((L-1)*r i - r j) * h p ≤ R p := by
  letI : IsFiniteMeasure (b.law p) := atomic_finite (b.summable hp)
  have he : spine i ∈ prefixSet j := by
    rw [prefix_mem]
    exact hij
  have hs : prefixSet j ⊆ branch j := Finset.subset_insert _ _
  have hl : LinearSet (prefixSet j) := fun _ _ hx hy => branch_linear j (hs hx) (hs hy)
  letI : DecidableEq Node := fun a b => Classical.propDecidable (a = b)
  have hw : atom (b.law p) (spine i) ≤
      (b.law p).real (↑(prefixSet j \ F : Finset Node) : Set Node) :=
    measureReal_mono (Set.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr ⟨he,hi⟩))
  rw [b.point hp,weight,LinearMap.smul_apply,smul_eq_mul] at hw
  have hh := hm _ hl
  rw [b.value hp,measureReal_compl (prefixSet j).measurableSet,b.real hp (prefixSet j),b.prefix_sum] at hh
  have hb := (add_le_add le_rfl (mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr hL.le))).trans hh
  linarith only [hb]

theorem margin_dominates (hm : (b.model hc hk).uniformMargin) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ K, h p ≤ C * R p := by
  obtain ⟨L,hL,F,hF⟩ := hm
  let i := F.sup depth + 1
  have hi : spine i ∉ F := by
    intro hx
    have hh : depth (spine i) ≤ F.sup depth := Finset.le_sup hx
    exact (Nat.not_succ_le_self _ hh)
  obtain ⟨u,hu⟩ := r_small zero_le_one (mul_pos (sub_pos.mpr hL) (r_pos i))
  rw [one_mul] at hu
  let j := max i u
  have hj : 0 < (L-1)*r i - r j :=
    sub_pos.mpr ((r_anti.antitone (le_max_right i u)).trans_lt hu)
  refine ⟨_,(inv_pos.mpr hj).le,?_⟩
  intro p hp
  rw [le_inv_mul_iff₀ hj]
  exact b.prefix_bound_of_margin hL hp (hF p hp) hi (le_max_left i u)

end TangentChains.Comb
