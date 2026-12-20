import ChainOptima.Capture

/-! Quantitative comparison with the trace of an arbitrary chain.
Obtain a genuine gap even when chain lengths are unbounded. -/

noncomputable section
namespace ChainOptima

open SharpChain
open scoped Classical

variable {α : Type*} {F U : Finset α} {f : α → ℝ} {L D : ℝ}

theorem finite_gap (F : Finset α) (f : α → ℝ) (D : ℝ) :
    ∃ e : ℝ, 0 < e ∧ ∀ T ⊆ F, (∑ x ∈ T, f x) < D → e ≤ D - ∑ x ∈ T, f x := by
  let V := F.powerset.filter fun T => (∑ x ∈ T, f x) < D
  by_cases hv : V.Nonempty
  · obtain ⟨T,hT,ht⟩ := V.exists_max_image (fun U => ∑ x ∈ U, f x) hv
    refine ⟨_,sub_pos.mpr (Finset.mem_filter.mp hT).2,?_⟩
    intro U hU he
    exact sub_le_sub_left (ht U (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hU,he⟩)) _
  exact ⟨1,one_pos,fun T hT ht =>
    (hv ⟨T,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hT,ht⟩⟩).elim⟩

theorem trace_compare (h : (∑ x ∈ U, f x) + (L-1) * (∑ x ∈ U \ F, f x) ≤ D) :
    (L-1) * (D - ∑ x ∈ U ∩ F, f x) ≤ L * (D - ∑ x ∈ U, f x) := by
  have he : U \ (U ∩ F) = U \ F := by
    ext x
    simp only [Finset.mem_sdiff,Finset.mem_inter]
    tauto
  have hb : (∑ x ∈ U \ F, f x) + (∑ x ∈ U ∩ F, f x) = ∑ x ∈ U, f x := by
    rw [← he]
    exact Finset.sum_sdiff Finset.inter_subset_left
  rw [← hb] at h ⊢
  linarith only [h]

variable [PartialOrder α]

def Wins (F : Finset α) (L : ℝ) (f : α → ℝ) (T : Finset α) : Prop :=
  T ⊆ F ∧ LinearSet T ∧ ∀ U : Finset α, LinearSet U →
    (∑ x ∈ U, f x) + (L-1) * (∑ x ∈ U \ F, f x) ≤ ∑ x ∈ T, f x

variable {T : Finset α}

theorem Wins.upper (h : Wins F L f T) (hL : 1 ≤ L) (hf : ∀ x, 0 ≤ f x) (hu : LinearSet U) :
    (∑ x ∈ U, f x) ≤ ∑ x ∈ T, f x :=
  (le_add_of_nonneg_right
    (mul_nonneg (sub_nonneg.mpr hL) (Finset.sum_nonneg fun _ _ => hf _))).trans (h.2.2 _ hu)

theorem Wins.gap (h : Wins F L f T) (hL : 1 < L) (hf : ∀ x, 0 ≤ f x) :
    ∃ e : ℝ, 0 < e ∧ ∀ U : Finset α, LinearSet U →
      (∑ x ∈ T, f x) < (∑ x ∈ U, f x) + e → (∑ x ∈ U, f x) = ∑ x ∈ T, f x := by
  obtain ⟨b,hb,hh⟩ := finite_gap F f (∑ x ∈ T, f x)
  have hp := zero_lt_one.trans hL
  refine ⟨_,div_pos (mul_pos (sub_pos.mpr hL) hb) hp,?_⟩
  intro U hu hn
  apply le_antisymm (h.upper hL.le hf hu)
  by_contra! hl
  have ht := (Finset.sum_le_sum_of_subset_of_nonneg
    (show U ∩ F ⊆ U from Finset.inter_subset_left) (fun x _ _ => hf x)).trans_lt hl
  have he := mul_le_mul_of_nonneg_left (hh _ Finset.inter_subset_right ht)
    (sub_pos.mpr hL).le
  have hh' := (div_le_iff₀' hp).mpr (he.trans (trace_compare (h.2.2 U hu)))
  linarith only [hh',hn]

end ChainOptima
