import TangentChains.RelativeLimits

/-! Every prescribed comparison factor follows from agreement
on finitely many membership indicators. There is no countability
assumption on the underlying order. -/

noncomputable section
namespace TangentChains

open ChainOptima.Positive Filter Topology SharpChain
open scoped Classical

variable {α : Type*}

theorem agreeing_subsequence (T U : Finset α → Finset α)
    (he : ∀ F, ∀ x ∈ F, (x ∈ T F ↔ x ∈ U F)) :
    ∃ (H : ℕ → Finset α) (A : Set α), IndicatorLimit (T ∘ H) A ∧ IndicatorLimit (U ∘ H) A := by
  let V : ℕ → Finset α := Nat.rec (motive := fun _ => Finset α) ∅ (fun _ F => F ∪ T F ∪ U F)
  have ha (j : ℕ) : V (j+1) = V j ∪ T (V j) ∪ U (V j) := rfl
  have hv : Monotone V := monotone_nat_of_le_succ fun j => by
    rw [ha]
    exact Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left
  obtain ⟨φ,A,hφ,hl⟩ := indicator_subsequence (T ∘ V)
  refine ⟨V ∘ φ,A,hl,?_⟩
  intro x
  rcases Classical.em (∃ j : ℕ, x ∈ V j) with hx|hx
  · obtain ⟨j,hj⟩ := hx
    filter_upwards [hl x,eventually_ge_atTop j] with i hi hij
    exact (he (V (φ i)) x ((show V j ⊆ V (φ i) from hv (hij.trans (hφ.id_le i))) hj)).symm.trans hi
  filter_upwards [hl x] with i hi
  have hh : x ∉ V (φ i + 1) := fun h => hx ⟨φ i+1,h⟩
  rw [ha] at hh
  simp only [Finset.mem_union,not_or] at hh
  exact (iff_of_false hh.2 hh.1.2).trans hi

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace α] [PartialOrder α] [MeasurableSingletonClass α]
    (C : Family E α) {g : ι → E →ₗ[ℝ] ℝ}

theorem finite_agreement (hk : Submodule.span ℝ C.cone = ⊤) (hd : DominationFor C.cone ι)
    (hg : C.formula g) (L : ℝ) :
    ∃ F : Finset α, ∀ (T U : Finset α), LinearSet T → LinearSet U →
      (∀ x ∈ F, (x ∈ T ↔ x ∈ U)) → ∀ p ∈ C.cone,
      (L-1) * (C.cost U p - C.value p) ≤ L * (C.cost T p - C.value p) := by
  by_contra! h
  choose T U ht hu he p hp hh using h
  obtain ⟨H,A,hl,hl'⟩ := agreeing_subsequence T U he
  obtain ⟨j,hj⟩ := (same_limit C hk hd hg hl hl' (fun j => ht (H j))
    (fun j => hu (H j)) L).exists
  exact (hh (H j)).not_ge (hj (p (H j)) (hp (H j)))

theorem relative_agreement (hk : Submodule.span ℝ C.cone = ⊤) (hd : DominationFor C.cone ι)
    (hg : C.formula g) {ε : ℝ} (he : 0 < ε) :
    ∃ F : Finset α, ∀ (T U : Finset α), LinearSet T → LinearSet U →
      (∀ x ∈ F, (x ∈ T ↔ x ∈ U)) → ∀ p ∈ C.cone,
      C.cost U p - C.value p ≤ (1+ε) * (C.cost T p - C.value p) := by
  obtain ⟨F,hF⟩ := finite_agreement C hk hd hg (1 + ε⁻¹)
  refine ⟨F,?_⟩
  intro T U ht hu ha p hp
  have hh := mul_le_mul_of_nonneg_left (hF T U ht hu ha p hp) he.le
  rw [← mul_assoc,← mul_assoc,add_sub_cancel_left,mul_inv_cancel₀ he.ne',one_mul,
    mul_add,mul_one,mul_inv_cancel₀ he.ne',add_comm ε] at hh
  exact hh

end TangentChains
