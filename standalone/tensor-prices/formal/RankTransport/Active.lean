module
public import RankTransport.Unique
public import RankTransport.Integral

/-!
# Reduction of any independent-input experiment to its effective pivots
-/

@[expose] public section

namespace PhasePrices.RankTransport
noncomputable section
open Finset Module Submodule
open scoped Classical


namespace Comparison

variable {K Ω R C J : Type*} [Field K] [Fintype Ω]
  [Fintype R] [Fintype C] [Fintype J] [DecidableEq J]
  {Y : J → Type*} [∀ j, Fintype (Y j)]

variable (L : Comparison K Ω R C Y)

abbrev Active := {r : R // L.b r < L.score r}

def errors (i : L.Active) := L.b i.val

def strengths (i : L.Active) := L.score i.val

lemma strengths_le (i : L.Active) : L.strengths i ≤ 1 / 2 :=
  strength_bound L.matrix L.b L.s i.val L.s_bound

lemma active_profile (p t : ℝ) (h0 : 0 ≤ p) (h : p < t) :
    rankAt L.matrix L.b L.s p t = profileCount L.errors L.strengths p t := by
  rw [rank_profile _ _ _ _ _ (h0.trans_lt h),profileCount]
  symm
  refine card_bij (fun i _ => i.val) ?_ ?_ ?_
  · intro i hi
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩
  · exact fun _ _ _ _ he => Subtype.ext he
  intro r hr
  obtain ⟨hb,hs⟩ := (mem_filter.mp hr).2
  exact ⟨⟨r,hb.trans_lt (h.trans_le hs)⟩,mem_filter.mpr ⟨mem_univ _,hb,hs⟩,rfl⟩

variable {I : Type*} [Fintype I]

def atProfile (b s : I → ℝ) :=
  ∀ p t, 0 ≤ p → p < t → t ≤ 1 / 2 →
    rankAt L.matrix L.b L.s p t = profileCount b s p t

lemma profile_match (b s : I → ℝ) (hb : ∀ i, 0 ≤ b i) (hbs : ∀ i, b i < s i)
    (hh : ∀ i, s i ≤ 1 / 2) (hd : L.atProfile b s) :
    ∃ e : I ≃ L.Active, (∀ i, L.errors (e i) = b i) ∧ ∀ i, L.strengths (e i) = s i := by
  apply matching_profiles b s L.errors L.strengths hbs (fun i => i.property)
  intro p t hpt
  by_cases hp : 0 ≤ p
  · by_cases ht : t ≤ 1 / 2
    · rw [← L.active_profile p t hp hpt,hd _ _ hp hpt ht]
    have hi (i) : ¬t ≤ s i := fun h => ht (h.trans (hh i))
    have hj (j) : ¬t ≤ L.strengths j := fun h => ht (h.trans (L.strengths_le j))
    simp [profileCount,hi,hj]
  have hi (i) : ¬b i ≤ p := fun h => hp ((hb i).trans h)
  have hj (j : L.Active) : ¬L.errors j ≤ p := fun h => hp ((L.b_nn _).trans h)
  simp [profileCount,hi,hj]

variable [Fintype K]

lemma sub_hits (f : I → R) (hf : Function.Injective f) (hp : ∀ i, 0 < L.score (f i))
    (T : Finset I) : hits L.ν (fun x i => L.good x (f i)) T ≤
      ∏ i ∈ T, (1 - L.score (f i)) := by
  have h := L.joint_success (T.image f) (by
    intro r hr
    obtain ⟨i,_,rfl⟩ := mem_image.mp hr
    exact hp i)
  rw [prod_image hf.injOn] at h
  refine le_trans (le_of_eq ?_) h
  simp only [hits,forall_mem_image]
  refine sum_congr rfl fun x _ => ?_
  congr 1

variable [DecidableEq I]

theorem upper_at_profile (b s : I → ℝ) (hb : ∀ i, 0 ≤ b i) (hbs : ∀ i, b i < s i)
    (hh : ∀ i, s i ≤ 1 / 2) (hd : L.atProfile b s)
    (w : I → ℝ) (hw : 0 ≤ w) : L.q ≤ objective b s w := by
  obtain ⟨e,he,hs⟩ := L.profile_match b s hb hbs hh hd
  let f (i) := (e i).val
  have hi : Function.Injective f := Subtype.val_injective.comp e.injective
  have he' (i) : L.b (f i) = b i := he i
  have hs' (i) : L.score (f i) = s i := hs i
  apply objective_upper L.μ L.ν (fun x i => L.good x (f i)) _ _ _ hw _ _
    L.μ_nn L.ν_nn L.μ_total
  · intro i
    rw [mean_word, ← he' i]
    refine le_trans (le_of_eq ?_) (L.error _)
    refine sum_congr rfl fun x _ => ?_
    unfold good; congr 1
  · intro T
    have h := L.sub_hits f hi (fun i => (hb i).trans_lt ((hbs i).trans_eq (hs' i).symm)) T
    simpa only [hs'] using h

end Comparison

end
end PhasePrices.RankTransport
