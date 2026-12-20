import ChainOptima.Positive.Unit

/-! In dimension at most two the normalized laws form a segment.
If all normalized laws are equal, the parameter section itself can
be unbounded and is not used. -/

noncomputable section
namespace ChainOptima.Positive.Family

open SharpChain SharpChain.Sample MeasureTheory Module
open scoped Classical NNReal

variable {E α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace α] [PartialOrder α] (C : Family E α)
    [FiniteDimensional ℝ E]

theorem unit_segment (hd : finrank ℝ E ≤ 2) (hcl : IsClosed C.cone) :
    ∃ x ∈ C.cone, ∃ y ∈ C.cone, ∀ p ∈ C.unit, ∃ t ∈ Set.Icc (0:ℝ) 1,
      ∀ S, C.mass S p = (1-t)*C.mass S x + t*C.mass S y := by
  by_cases h : ∃ S x y, x ∈ C.unit ∧ y ∈ C.unit ∧ C.mass S x ≠ C.mass S y
  · obtain ⟨S,u,v,hu,hv,hne⟩ := h
    have hs := C.separates hd hu hv hne
    have hk := C.compact_unit hcl (by
      intro q hq hq0
      apply lt_of_le_of_ne (C.total_nonneg hq)
      intro hz
      exact hq0 (hs q 0 (hz.symm.trans (map_zero _).symm)
        ((C.mass_at_zero hq hz.symm _).trans (map_zero _).symm)))
    have hc := (C.mass S).continuous_of_finiteDimensional.continuousOn (s := C.unit)
    obtain ⟨x,hx,hmin⟩ := hk.exists_isMinOn ⟨u,hu⟩ hc
    obtain ⟨y,hy,hmax⟩ := hk.exists_isMaxOn ⟨u,hu⟩ hc
    have h1 := isMinOn_iff.mp hmin
    have h2 := isMaxOn_iff.mp hmax
    have hdlt : C.mass S x < C.mass S y := by
      by_contra! hh
      exact hne (le_antisymm ((h2 u hu).trans (hh.trans (h1 v hv)))
        ((h2 v hv).trans (hh.trans (h1 u hu))))
    refine ⟨x,hx.1,y,hy.1,fun p hp => ?_⟩
    let t := (C.mass S p-C.mass S x)/(C.mass S y-C.mass S x)
    have hpos := sub_pos.mpr hdlt
    have ht : t ∈ Set.Icc (0:ℝ) 1 := by
      refine ⟨div_nonneg (sub_nonneg.mpr (h1 p hp)) hpos.le,?_⟩
      exact (div_le_one hpos).mpr (sub_le_sub (h2 p hp) le_rfl)
    have he : p = (1-t) • x + t • y := by
      apply hs
      · rw [map_add,map_smul,map_smul,hx.2,hy.2,hp.2,smul_eq_mul,smul_eq_mul]
        ring
      have hh : t * (C.mass S y-C.mass S x) = C.mass S p-C.mass S x :=
        div_mul_cancel₀ _ hpos.ne'
      rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
      linarith only [hh]
    refine ⟨t,ht,fun A => ?_⟩
    exact (congrArg (C.mass A) he).trans (by rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul])
  by_cases hm : C.unit.Nonempty
  · obtain ⟨x,hx⟩ := hm
    refine ⟨x,hx.1,x,hx.1,fun p hp => ⟨0,⟨le_rfl,zero_le_one⟩,fun S => ?_⟩⟩
    have he : C.mass S p = C.mass S x := not_ne_iff.mp (fun hn => h ⟨S,p,x,hp,hx,hn⟩)
    simp [he]
  exact ⟨0,C.zero,0,C.zero,fun p hp => (hm ⟨p,hp⟩).elim⟩

theorem two_coefficients (hd : finrank ℝ E ≤ 2) (hcl : IsClosed C.cone) :
    ∃ x ∈ C.cone, ∃ y ∈ C.cone, ∀ p ∈ C.cone, ∃ a b : ℝ≥0,
      ∀ S, C.mass S p = a*C.mass S x + b*C.mass S y := by
  obtain ⟨x,hx,y,hy,he⟩ := C.unit_segment hd hcl
  refine ⟨x,hx,y,hy,fun p hp => ?_⟩
  rcases (C.total_nonneg hp).eq_or_lt with hz|ht
  · refine ⟨0,0,fun S => ?_⟩
    simp [C.mass_at_zero hp hz.symm S]
  obtain ⟨t,ht',hf⟩ := he _ (C.normalized hp ht)
  refine ⟨⟨C.total p*(1-t),mul_nonneg ht.le (sub_nonneg.mpr ht'.2)⟩,
    ⟨C.total p*t,mul_nonneg ht.le ht'.1⟩,fun S => ?_⟩
  have hh := congrArg (fun r : ℝ => C.total p * r) (hf S)
  simp only [map_smul,smul_eq_mul,← mul_assoc,mul_inv_cancel₀ ht.ne',one_mul] at hh
  rw [NNReal.coe_mk,NNReal.coe_mk]
  linarith only [hh]

end ChainOptima.Positive.Family
