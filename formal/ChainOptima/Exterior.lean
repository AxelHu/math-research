import ChainOptima.Margin

/-! Exact stability under independent changes to the point weights
outside a finite set. The total mass and the atomless part may change. -/

noncomputable section
namespace ChainOptima

open SharpChain SharpChain.Sample MeasureTheory
open scoped Classical

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {B L : ℝ}
    {T F : Finset α}

structure Exterior (F : Finset α) (B : ℝ) (μ ν : Measure α) : Prop where
  fixed : ∀ x ∈ F, atom ν x = atom μ x
  upper : ∀ x ∉ F, atom ν x ≤ B * atom μ x

theorem real_atoms (μ : Measure α) [IsFiniteMeasure μ] (T : Finset α) :
    μ.real T = ∑ x ∈ T, atom μ x := (sum_measureReal_singleton _).symm

theorem Exterior.on_set (h : Exterior F B μ ν) (ht : T ⊆ F) :
    ν.real T = μ.real T := by
  rw [real_atoms,real_atoms]
  exact Finset.sum_congr rfl (fun x hx => h.fixed x (ht hx))

theorem Exterior.bounds (h : Exterior F B μ ν) (T : Finset α) :
    μ.real T - μ.real ((T \ F : Finset α) : Set α) ≤ ν.real T ∧
      ν.real T ≤ μ.real T + (B-1) * μ.real ((T \ F : Finset α) : Set α) := by
  have hb (ρ : Measure α) [IsFiniteMeasure ρ] :
      ρ.real ((T \ F : Finset α) : Set α) + ρ.real ((T ∩ F : Finset α) : Set α) = ρ.real T := by
    have he : T \ (T ∩ F) = T \ F := by
      ext x
      simp only [Finset.mem_sdiff,Finset.mem_inter]
      tauto
    rw [real_atoms,real_atoms,real_atoms,← he]
    exact Finset.sum_sdiff Finset.inter_subset_left
  have he := h.on_set (show T ∩ F ⊆ F from Finset.inter_subset_right)
  have hh : ν.real ((T \ F : Finset α) : Set α) ≤ B * μ.real ((T \ F : Finset α) : Set α) := by
    rw [real_atoms,real_atoms,Finset.mul_sum]
    exact Finset.sum_le_sum fun x hx => h.upper x (Finset.mem_sdiff.mp hx).2
  have hz : 0 ≤ ν.real ((T \ F : Finset α) : Set α) := measureReal_nonneg
  constructor <;> linarith only [hb μ,hb ν,he,hh,hz]

variable [PartialOrder α]

theorem Margin.exterior_cost (hm : Margin F L μ) (hL : 1 < L)
    (h : Exterior F B μ ν) (hb : B ≤ L) :
    chainDistance ν = ν.real Set.univ - (μ.real Set.univ - chainDistance μ) := by
  obtain ⟨U,hu⟩ := (hm.captures hL).maximize
  have ht := Wins.best (T := U) hu hL.le
  apply le_antisymm
  · refine (distance_le ν U ht.1).trans_eq ?_
    rw [← ht.2,measureReal_compl U.measurableSet,measureReal_compl U.measurableSet,h.on_set hu.1]
    ring
  apply le_csInf (outside_nonempty _)
  rintro _ ⟨T,ht,rfl⟩
  have hh := hm T ht
  rw [measureReal_compl T.measurableSet] at hh ⊢
  have he := mul_le_mul_of_nonneg_right hb
    (show 0 ≤ μ.real ((T \ F : Finset α) : Set α) from measureReal_nonneg)
  linarith only [hh,he,(h.bounds T).2]

theorem Margin.exterior_defect (hm : Margin F L μ) (hL : 1 < L)
    (h : Exterior F B μ ν) (hb : 1 ≤ B) (hB : B ≤ L) (ht : LinearSet T) :
    (L-B) * (μ.real (T : Set α)ᶜ - chainDistance μ) ≤
      (L-1) * (ν.real (T : Set α)ᶜ - chainDistance ν) ∧
    (L-1) * (ν.real (T : Set α)ᶜ - chainDistance ν) ≤
      L * (μ.real (T : Set α)ᶜ - chainDistance μ) := by
  have ha := hm T ht
  rw [measureReal_compl T.measurableSet] at ha
  rw [hm.exterior_cost hL h hB,measureReal_compl T.measurableSet,measureReal_compl T.measurableSet]
  constructor
  · have hh := mul_le_mul_of_nonneg_left (h.bounds T).2 (sub_nonneg.mpr hL.le)
    linarith only [hh,mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hb)]
  have hh := mul_le_mul_of_nonneg_left (h.bounds T).1 (sub_nonneg.mpr hL.le)
  linarith only [hh,ha]

theorem Margin.exterior_optima (hm : Margin F L μ) (h : Exterior F B μ ν)
    (hb : 1 ≤ B) (hB : B < L) :
    BestChain ν T ↔ BestChain μ T := by
  have hl := hb.trans_lt hB
  constructor
  · intro ht
    have hh := (hm.exterior_defect hl h hb hB.le ht.1).1
    rw [ht.2,sub_self,mul_zero] at hh
    exact ⟨ht.1,le_antisymm (sub_nonpos.mp (nonpos_of_mul_nonpos_right hh (sub_pos.mpr hB)))
      (distance_le μ T ht.1)⟩
  intro ht
  have hh := (hm.exterior_defect hl h hb hB.le ht.1).2
  rw [ht.2,sub_self,mul_zero] at hh
  exact ⟨ht.1,le_antisymm (sub_nonpos.mp (nonpos_of_mul_nonpos_right hh (sub_pos.mpr hl)))
    (distance_le ν T ht.1)⟩

end ChainOptima
