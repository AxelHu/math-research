import TangentChains.Domination
import TangentChains.ContactLimits

/-! Under D, chains with the same indicator limit have uniformly
asymptotically equal deficits, counting common zeros without division. -/

noncomputable section
namespace TangentChains

open ChainOptima.Positive Filter Topology SharpChain

variable {E ι α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} {F : ι → E →ₗ[ℝ] ℝ} {R : E → ℝ}

theorem DominationFor.eventual (hd : DominationFor K ι) (hk : Submodule.span ℝ K = ⊤)
    (hm : MaximumOn K F R) (hr : ∀ p ∈ K, 0 ≤ R p) {f : ℕ → E →ₗ[ℝ] ℝ}
    (ht : ∀ p ∈ K, Tendsto (fun j => f j p) atTop (𝓝 0))
    (hf : ∀ᶠ j in atTop, f j ∈ Submodule.span ℝ (DualFace K R)) :
    ∀ᶠ j in atTop, ∀ p ∈ K, 0 ≤ R p + f j p := by
  obtain ⟨C,hC,hb⟩ := hd.relative hm hr
  have hu := Metric.tendsto_nhds.mp (norm_of_pointwise hk ht) (1/C) (div_pos one_pos hC)
  filter_upwards [hf,hu] with j hj hj'
  rw [dist_zero_right] at hj'
  intro p hp
  have hh := hb _ hj p hp
  have hl := mul_le_mul_of_nonneg_right ((lt_div_iff₀ hC).mp hj').le (hr _ hp)
  linarith only [hh,hl,neg_le_abs (f j p)]

variable [MeasurableSpace α] [PartialOrder α] [MeasurableSingletonClass α]
    (C : Family E α) {A : Set α} {T U : ℕ → Finset α} {g : ι → E →ₗ[ℝ] ℝ}

theorem same_limit (hk : Submodule.span ℝ C.cone = ⊤) (hd : DominationFor C.cone ι)
    (hg : C.formula g) (ht : IndicatorLimit T A) (hu : IndicatorLimit U A)
    (hl : ∀ j, LinearSet (T j)) (hl' : ∀ j, LinearSet (U j)) (L : ℝ) :
    ∀ᶠ j in atTop, ∀ p ∈ C.cone,
      (L-1) * (C.cost (U j) p - C.value p) ≤ L * (C.cost (T j) p - C.value p) := by
  let f (j : ℕ) := L • variation C A (T j) - (L-1) • variation C A (U j)
  have hv (p) (hp : p ∈ C.cone) : Tendsto (fun j => f j p) atTop (𝓝 0) := by
    have hx := ((variation_limit C ht p hp).const_mul L).sub
      ((variation_limit C hu p hp).const_mul (L-1))
    simpa only [f,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,mul_zero,sub_zero] using hx
  have hf : ∀ᶠ j in atTop, f j ∈ Submodule.span ℝ (DualFace C.cone (slack C A)) := by
    filter_upwards [variation_in_face C ht hl,variation_in_face C hu hl'] with j hj hj'
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hj) (Submodule.smul_mem _ _ hj')
  have hs := hd.eventual hk (slack_maximum C hg A)
    (fun p hp => sub_nonneg.mpr (slack_upper C ht hl _ hp)) hv hf
  filter_upwards [hs] with j hj
  intro p hp
  have he := hj _ hp
  simp only [f,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul] at he
  rw [← slack_shift C hp ht.countable,← slack_shift C hp ht.countable]
  linarith only [he]

end TangentChains
