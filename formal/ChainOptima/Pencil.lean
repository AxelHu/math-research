import ChainOptima.Cone

/-! A separating family of finitely many linear forms for a pair
of measures. It supplies an exact first change of optimizer. -/

noncomputable section
namespace ChainOptima

open SharpChain MeasureTheory
open scoped Classical NNReal

variable {α : Type*} [MeasurableSpace α] [PartialOrder α] {μ ν : Measure α}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]

def PencilFinite (μ ν : Measure α) : Prop :=
  ∀ a b : ℝ≥0, AllFinite (a • μ + b • ν)

def PencilFamily (μ ν : Measure α) (G : Finset (Finset α)) : Prop :=
  (∀ T ∈ G, LinearSet T) ∧ ∀ a b : ℝ≥0, ∃ T ∈ G, BestChain (a • μ + b • ν) T

theorem pencil_family [MeasurableSingletonClass α] (h : PencilFinite μ ν) :
    ∃ G, PencilFamily μ ν G := by
  let m : Bool → Measure α := fun i => if i then μ else ν
  haveI (i : Bool) : IsFiniteMeasure (m i) := by cases i <;> simp [m] <;> infer_instance
  have hm (a : Bool → ℝ≥0) : AllFinite (∑ i, a i • m i) := by
    simpa [Fintype.sum_bool,m] using h (a true) (a false)
  obtain ⟨F,hF⟩ := (cone_criterion m one_lt_two).mp hm
  refine ⟨coreCandidates F,fun _ ht => (mem_coreCandidates.mp ht).1,?_⟩
  intro a b
  have hc := hF (fun i => if i then a else b)
  have he : (∑ i, (if i then a else b) • m i) = a • μ + b • ν := by
    simp [m]
  rw [he] at hc
  obtain ⟨T,ht⟩ := hc.maximize
  exact ⟨T,mem_coreCandidates.mpr ⟨ht.2.1,ht.1⟩,Wins.best (T := T) ht one_le_two⟩

def deficit (μ : Measure α) (T : Finset α) : ℝ :=
  μ.real (T : Set α)ᶜ - chainDistance μ

def saving (μ ν : Measure α) (T : Finset α) : ℝ :=
  slope μ ν - ν.real (T : Set α)ᶜ

structure FirstChange (μ ν : Measure α) (t : ℝ) : Prop where
  pos : 0 < t
  bound : ∀ T : Finset α, LinearSet T → t * saving μ ν T ≤ deficit μ T
  attained : ∃ T : Finset α, LinearSet T ∧ 0 < saving μ ν T ∧ t * saving μ ν T = deficit μ T

omit [IsFiniteMeasure μ] [IsFiniteMeasure ν] in
theorem positive_deficit {T : Finset α} (ht : LinearSet T) (hs : 0 < saving μ ν T) :
    0 < deficit μ T := by
  apply sub_pos.mpr
  apply (distance_le μ T ht).lt_of_ne
  intro he
  exact (sub_pos.mp hs).not_ge (slope_le ν ⟨ht,he.symm⟩)

theorem finite_change {G : Finset (Finset α)} (h : PencilFamily μ ν G)
    (hs : chainDistance ν < slope μ ν) : ∃ t, FirstChange μ ν t := by
  let A := G.filter fun T => 0 < saving μ ν T
  have ha : A.Nonempty := by
    obtain ⟨T,ht,hb⟩ := h.2 0 1
    have he : (0 : ℝ≥0) • μ + (1 : ℝ≥0) • ν = ν := by
      apply measure_ext_real
      intro E
      rw [pair_real]
      simp
    rw [he] at hb
    exact ⟨T,Finset.mem_filter.mpr ⟨ht,sub_pos.mpr (hb.2.trans_lt hs)⟩⟩
  obtain ⟨T,ht,hm⟩ := A.exists_min_image (fun U => deficit μ U / saving μ ν U) ha
  obtain ⟨hT,hp⟩ := Finset.mem_filter.mp ht
  let t := deficit μ T / saving μ ν T
  have ht' := h.1 T hT
  have hpos : 0 < t := div_pos (positive_deficit ht' hp) hp
  refine ⟨t,hpos,?_,T,ht',hp,div_mul_cancel₀ _ hp.ne'⟩
  intro U hu
  obtain ⟨V,hV,hv⟩ := h.2 1 t.toNNReal
  have he : t * saving μ ν V ≤ deficit μ V := by
    rcases lt_or_ge 0 (saving μ ν V) with hh|hh
    · exact (le_div_iff₀ hh).mp (hm V (Finset.mem_filter.mpr ⟨hV,hh⟩))
    exact (mul_nonpos_of_nonneg_of_nonpos hpos.le hh).trans
      (sub_nonneg.mpr (distance_le μ V hv.1))
  have hh := hv.compare U hu
  rw [pair_real,pair_real,Real.coe_toNNReal _ hpos.le,NNReal.coe_one,one_mul,one_mul] at hh
  unfold saving deficit at he ⊢
  linarith only [he,hh]

theorem first_change_exists [MeasurableSingletonClass α] (h : PencilFinite μ ν)
    (hs : chainDistance ν < slope μ ν) : ∃ t, FirstChange μ ν t := by
  obtain ⟨_,hG⟩ := pencil_family h
  exact finite_change hG hs

end ChainOptima
