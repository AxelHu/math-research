import ChainOptima.Face
import ChainOptima.Truncation

/-! Pointwise separation on a finitely generated cone is equivalent
to uniform finite determination with an arbitrary prescribed margin.
No chain-finiteness assumption on the support is needed. -/

noncomputable section
namespace ChainOptima

open SharpChain MeasureTheory SharpChain.Sample
open scoped Classical NNReal

variable {α ι : Type*} [PartialOrder α] {F : Finset α} {L : ℝ}

theorem Captures.scale {f g : α → ℝ} {s : ℝ} (h : Captures F L f) (hs : 0 ≤ s)
    (he : ∀ x, g x = s * f x) : Captures F L g := by
  intro T ht
  obtain ⟨U,hU,hu,hb⟩ := h T ht
  refine ⟨U,hU,hu,?_⟩
  simp only [he,← Finset.mul_sum]
  linarith only [mul_le_mul_of_nonneg_left hb hs]

variable [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype ι]
    (μ : ι → Measure α) [∀ i, IsFiniteMeasure (μ i)]

theorem normalize_capture (hL : 1 < L)
    (hF : ∀ a ∈ face (Finset.univ : Finset ι), Margin F L (average μ a))
    (a : ι → ℝ≥0) : Captures F L (atom (∑ i, a i • μ i)) := by
  let s := ∑ i, (a i : ℝ)
  have hs : 0 ≤ s := Finset.sum_nonneg fun i _ => (a i).coe_nonneg
  rcases hs.eq_or_lt with he|hp
  · have hz (i) : (a i : ℝ) = 0 := le_antisymm
      ((Finset.single_le_sum (fun j _ => (a j).coe_nonneg) (Finset.mem_univ i)).trans_eq he.symm)
      (a i).coe_nonneg
    have hh (x) : atom (∑ i, a i • μ i) x = 0 := by
      unfold atom
      rw [mixture_real]
      simp only [hz,zero_mul,Finset.sum_const_zero]
    intro T _
    refine ⟨∅,Finset.empty_subset _,fun _ _ hx _ => (Finset.notMem_empty _ hx).elim,?_⟩
    simp [hh]
  let b := fun i => (a i : ℝ) / s
  have hb : b ∈ face Finset.univ := by
    refine ⟨⟨fun i => div_nonneg (a i).coe_nonneg hs,?_⟩,fun i hi => (hi (Finset.mem_univ i)).elim⟩
    simp only [b,div_eq_mul_inv,← Finset.sum_mul]
    exact mul_inv_cancel₀ hp.ne'
  apply (hF b hb).captures hL |>.scale hs
  intro x
  unfold atom
  rw [mixture_real,average_real μ hb.1.1,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_assoc]
  simp only [b,mul_div_cancel₀ _ hp.ne']

theorem cone_criterion (hL : 1 < L) :
    (∀ a : ι → ℝ≥0, AllFinite (∑ i, a i • μ i)) ↔
      ∃ F : Finset α, ∀ a : ι → ℝ≥0, Captures F L (atom (∑ i, a i • μ i)) := by
  constructor
  · intro h
    obtain ⟨F,hF⟩ := face_reduction α (Finset.univ : Finset ι) hL μ
      (fun i => inferInstance) (fun a _ => h (fun i => (a i).toNNReal))
    exact ⟨F,normalize_capture μ hL hF⟩
  rintro ⟨F,hF⟩ a
  exact (capture_criterion _ hL).mp ⟨F,hF a⟩

theorem cone_margin (hL : 1 < L) :
    (∀ a : ι → ℝ≥0, ∃ e, DistanceGap (∑ i, a i • μ i) e) ↔
      ∃ F : Finset α, ∀ a : ι → ℝ≥0, Margin F L (∑ i, a i • μ i) := by
  constructor
  · intro h
    obtain ⟨F,hF⟩ := (cone_criterion μ hL).mp (fun a => (gap_criterion _).mp (h a))
    exact ⟨F,fun a => (hF a).margin hL.le⟩
  rintro ⟨F,hF⟩ a
  exact (gap_criterion _).mpr ((hF a).all_finite hL)

theorem separated_fan (h : ∀ a : ι → ℝ≥0, AllFinite (∑ i, a i • μ i)) :
    ∃ G : Finset (Finset α), (∀ T ∈ G, LinearSet T) ∧
      ∀ a : ι → ℝ≥0,
        IsLeast ((fun T : Finset α => ∑ i, (a i:ℝ) * (μ i).real (T : Set α)ᶜ) '' (G : Set _))
          (chainDistance (∑ i, a i • μ i)) ∧
        ∀ U, BestChain (∑ i, a i • μ i) U →
          positiveCore (atom (∑ i, a i • μ i)) U ∈ G := by
  obtain ⟨F,hF⟩ := (cone_criterion μ one_lt_two).mp h
  refine ⟨coreCandidates F,fun _ hT => (mem_coreCandidates.mp hT).1,?_⟩
  intro a
  obtain ⟨T,ht⟩ := (hF a).maximize
  have hb := Wins.best (T := T) ht one_le_two
  refine ⟨⟨⟨T,mem_coreCandidates.mpr ⟨hb.1,ht.1⟩,?_⟩,?_⟩,?_⟩
  · exact (mixture_real μ a (T : Set α)ᶜ).symm.trans hb.2
  · rintro _ ⟨U,hU,rfl⟩
    exact (distance_le _ _ (mem_coreCandidates.mp hU).1).trans_eq (mixture_real μ a (U : Set α)ᶜ)
  intro U hU
  exact mem_coreCandidates.mpr ⟨(positiveCore_mem hU.1).1,(hF a).support one_lt_two hU⟩

end ChainOptima
