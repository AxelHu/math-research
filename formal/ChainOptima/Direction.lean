import ChainOptima.Transfer

/-! The exact right slope exists even if the secondary infimum is
unattained. Only the possible improvement over the secondary infimum
on primary optimizers enters the guaranteed interval of linearity. -/

noncomputable section
namespace ChainOptima

open SharpChain MeasureTheory
open scoped NNReal

variable {α : Type*} [MeasurableSpace α] [PartialOrder α]
    {μ ν : Measure α} {T : Finset α} {e : ℝ}

def secondarySet (μ ν : Measure α) : Set ℝ :=
  {z | ∃ T, BestChain μ T ∧ ν.real (T : Set α)ᶜ = z}

def slope (μ ν : Measure α) : ℝ := sInf (secondarySet μ ν)

theorem DistanceGap.secondary_nonempty (h : DistanceGap μ e) (ν : Measure α) :
    (secondarySet μ ν).Nonempty := by
  obtain ⟨T,hT⟩ := h.attained
  exact ⟨_,T,hT,rfl⟩

theorem DistanceGap.secondary_lower (h : DistanceGap μ e) {c : ℝ}
    (hc : ∀ U, BestChain μ U → c ≤ ν.real (U : Set α)ᶜ) : c ≤ slope μ ν := by
  apply le_csInf (h.secondary_nonempty _)
  rintro _ ⟨U,hU,rfl⟩
  exact hc U hU

theorem slope_le (ν : Measure α) (ht : BestChain μ T) :
    slope μ ν ≤ ν.real (T : Set α)ᶜ := by
  refine csInf_le ?_ ⟨T,ht,rfl⟩
  use 0
  rintro _ ⟨U,_,rfl⟩
  exact ENNReal.toReal_nonneg

theorem DistanceGap.lower_slope (h : DistanceGap μ e) (ν : Measure α) :
    chainDistance ν ≤ slope μ ν :=
  h.secondary_lower fun U hU => distance_le _ U hU.1

theorem LexChain.slope_eq (ht : LexChain μ ν T) :
    slope μ ν = ν.real (T : Set α)ᶜ := by
  refine le_antisymm (slope_le _ ht.1) (le_csInf ⟨_,T,ht.1,rfl⟩ ?_)
  rintro _ ⟨U,hU,rfl⟩
  exact ht.2 U hU

variable [IsFiniteMeasure μ] [IsFiniteMeasure ν] {a b : ℝ≥0}

omit [IsFiniteMeasure μ] in
theorem DistanceGap.slope_le_total (h : DistanceGap μ e) (ν : Measure α) [IsFiniteMeasure ν] :
    slope μ ν ≤ ν.real Set.univ := by
  obtain ⟨T,hT⟩ := h.attained
  exact (slope_le _ hT).trans (measureReal_mono (Set.subset_univ _))

theorem DistanceGap.affine_upper (h : DistanceGap μ e) (ν : Measure α) [IsFiniteMeasure ν]
    (a b : ℝ≥0) :
    chainDistance (a • μ + b • ν) ≤ a * chainDistance μ + b * slope μ ν := by
  have he (T) (ht : BestChain μ T) :
      chainDistance (a • μ + b • ν) ≤ a * chainDistance μ + b * ν.real (T : Set α)ᶜ := by
    have hh := distance_le (a • μ + b • ν) T ht.1
    rwa [pair_real,ht.2] at hh
  rcases b.coe_nonneg.eq_or_lt with hb|hb
  · obtain ⟨T,ht⟩ := h.attained
    simpa only [← hb,zero_mul] using he T ht
  rw [← sub_le_iff_le_add',← div_le_iff₀' hb]
  exact h.secondary_lower fun T ht => (div_le_iff₀' hb).mpr
    (sub_le_iff_le_add'.mpr (he T ht))

theorem DistanceGap.affine_exact (h : DistanceGap μ e)
    (hs : (b:ℝ) * (slope μ ν - chainDistance ν) ≤ (a:ℝ) * e) :
    chainDistance (a • μ + b • ν) = a * chainDistance μ + b * slope μ ν := by
  refine le_antisymm (h.affine_upper _ _ _) (le_csInf (outside_nonempty _) ?_)
  rintro _ ⟨T,ht,rfl⟩
  rw [pair_real]
  rcases lt_or_ge (μ.real (T : Set α)ᶜ) (chainDistance μ + e) with hv|hv
  · have hb := h.gap T ht hv
    rw [hb.2]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (slope_le _ hb) b.coe_nonneg)
  have hm := mul_le_mul_of_nonneg_left hv a.coe_nonneg
  have hn := mul_le_mul_of_nonneg_left (distance_le ν T ht) b.coe_nonneg
  linarith only [hm,hn,hs]

end ChainOptima
