import TangentChains.Domination
import TangentChains.AxisCover
import TangentChains.ExceptionalRay

/-! Sharp global thresholds for D and S. The number of forms is
the cardinality of any finite index type, with repetitions allowed. -/

noncomputable section
namespace TangentChains

open scoped Classical

variable {ι κ : Type*}

theorem StableFor.of_surjection {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E} (hs : StableFor K ι)
    {e : ι → κ} (he : Function.Surjective e) : StableFor K κ := by
  intro F R hm hr
  refine hs (fun i => F (e i)) R ?_ hr
  intro p hp
  obtain ⟨j,hj⟩ := (hm p hp).2
  obtain ⟨i,rfl⟩ := he j
  exact ⟨fun l => (hm p hp).1 _,i,hj⟩

namespace Marked

variable {n : ℕ} {k : Fin n} {h : Space n →ₗ[ℝ] ℝ}
    {F : ι → Space n →ₗ[ℝ] ℝ} [Fintype ι]

theorem lifted_margin (hc : Fintype.card ι < n) (hk : k.val + 1 = n)
    (hh : h ∈ DualPos (lifted k)) (hy : PositiveCover (lifted k) F h) :
    Margin (lifted k) F h := by
  by_cases he : ∃ p ∈ lifted k, p ≠ 0 ∧ ∀ i, F i p ≤ 0
  case neg =>
    push Not at he
    exact (cone_hyp k).margin_without_zero he h
  obtain ⟨p,hp,hne,hf⟩ := he
  rcases ((lift_image k).nonneg p hp).eq_or_lt with h0|hs
  · change 0 = p.2.1 at h0
    obtain ⟨b,_,ha,_,_,_,he⟩ := hp
    rw [← h0,zero_smul] at he
    have heq : p = p.1 • axis n := by
      apply Prod.ext
      · simp [axis]
      apply Prod.ext <;> simp [axis,he,← h0]
    have hpos : 0 < p.1 := lt_of_le_of_ne ha fun hz => hne
      (heq.trans (by rw [← hz,zero_smul]))
    refine axis_margin hc hk hh ?_ hy
    intro i
    have hu := hf i
    rw [heq,map_smul,smul_eq_mul] at hu
    exact nonpos_of_mul_nonpos_right hu hpos
  refine (cone_hyp k).margin_of_contact hp ?_ hh (hy.vanish hh hp hf) hf hy
  intro f hf' g hg' hf0 hg0
  exact unique_support hk hp hs ⟨hf',hf0⟩ ⟨hg',hg0⟩

theorem lifted_domination (hc : Fintype.card ι < n) (hk : k.val + 1 = n) :
    DominationFor (lifted k) ι := by
  intro F R hm hr h hh
  exact (lifted_margin hc hk (fun p hp => (hh p hp).1)
    (hm.cover hr hh)).dominates hm hr

theorem stable_iff (hn : 2 ≤ n) (hk : k.val + 1 = n) :
    StableFor (lifted k) ι ↔ Fintype.card ι < n := by
  refine ⟨fun hs => ?_,fun hc => (lifted_domination hc hk).stable⟩
  by_contra! hc
  letI : Nonempty (Fin n) := ⟨k⟩
  have he : Fintype.card (Fin n) ≤ Fintype.card ι := by simpa using hc
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le he
  exact lifted_unstable k hn (hs.of_surjection (Function.invFun_surjective e.injective))

theorem domination_iff (hn : 2 ≤ n) (hk : k.val + 1 = n) :
    DominationFor (lifted k) ι ↔ Fintype.card ι < n :=
  ⟨fun hd => (stable_iff hn hk).mp hd.stable,fun hc => lifted_domination hc hk⟩

end Marked
end TangentChains
