import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

/-! Cover a neighborhood of each point of a simplex by short segments
from that point to the correspondingly scaled boundary faces. -/

noncomputable section
namespace ChainOptima

open Set Filter Topology
open scoped Classical

variable {ι : Type*} [Fintype ι] {S : Finset ι} {a b c : ι → ℝ} {δ t : ℝ}

def face (S : Finset ι) : Set (ι → ℝ) :=
  stdSimplex ℝ ι ∩ {a | ∀ i, i ∉ S → a i = 0}

theorem face_compact (S : Finset ι) : IsCompact (face S) := by
  apply (isCompact_stdSimplex ℝ ι).inter_right
  simp only [Set.setOf_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun _ =>
    isClosed_eq (continuous_apply i) continuous_const

theorem face_erase {i : ι} (hc : c ∈ face (S.erase i)) : c ∈ face S :=
  ⟨hc.1,fun j hj => hc.2 j (fun h => hj (Finset.mem_of_mem_erase h))⟩

def segmentPoint (a c : ι → ℝ) (t : ℝ) : ι → ℝ := fun i => (1-t) * a i + t * c i

theorem face_segment (ha : a ∈ face S) (hc : c ∈ face S) (ht : t ∈ Icc (0:ℝ) 1) :
    segmentPoint a c t ∈ face S := by
  refine ⟨⟨fun i => add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (ha.1.1 i))
    (mul_nonneg ht.1 (hc.1.1 i)),?_⟩,?_⟩
  · simp only [segmentPoint,Finset.sum_add_distrib,← Finset.mul_sum,ha.1.2,hc.1.2]
    ring
  intro i hi
  simp [segmentPoint,ha.2 i hi,hc.2 i hi]

theorem face_near (a : ι → ℝ) (S : Finset ι) (hδ : 0 < δ) :
    ∀ᶠ b in 𝓝[face S] a, b ∈ face S ∧ ∀ i, 0 < a i → (1-δ) * a i < b i := by
  refine Eventually.and self_mem_nhdsWithin ?_
  apply eventually_all.mpr
  intro i
  by_cases h : 0 < a i
  · have hl : (1-δ) * a i < a i := by linarith only [mul_pos hδ h]
    have hh := (continuous_apply i : Continuous fun x : ι → ℝ => x i).continuousWithinAt
      (x := a) (s := face S)
    exact (hh.eventually (eventually_gt_nhds hl)).mono fun _ he _ => he
  exact Eventually.of_forall fun _ hp => (h hp).elim

theorem simplex_decrease (ha : a ∈ stdSimplex ℝ ι) (hb : b ∈ stdSimplex ℝ ι)
    (hne : b ≠ a) : ∃ i, b i < a i := by
  by_contra! hm
  have hs : ∃ i, a i < b i := by
    by_contra! ht
    exact hne (funext fun i => le_antisymm (ht i) (hm i))
  obtain ⟨i,hi⟩ := hs
  have hh := Finset.sum_lt_sum (s := Finset.univ)
    (fun j _ => hm j) ⟨i,Finset.mem_univ _,hi⟩
  rw [ha.2,hb.2] at hh
  exact lt_irrefl _ hh

theorem boundary_direction (ha : a ∈ face S) (hb : b ∈ face S) (hne : b ≠ a)
    (hn : ∀ i, 0 < a i → (1-δ) * a i < b i) :
    ∃ i ∈ S, ∃ c ∈ face (S.erase i), ∃ t : ℝ, 0 < t ∧ t < δ ∧ b = segmentPoint a c t := by
  obtain ⟨j,hj⟩ := simplex_decrease ha.1 hb.1 hne
  have hj' := (hb.1.1 j).trans_lt hj
  let A := Finset.univ.filter fun i => 0 < a i
  obtain ⟨i,hi,hm⟩ := A.exists_min_image (fun i => b i / a i)
    ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj'⟩⟩
  have hp := (Finset.mem_filter.mp hi).2
  have hs : i ∈ S := by_contra fun h => hp.ne' (ha.2 _ h)
  let u := b i / a i
  have hu : 1-δ < u := (lt_div_iff₀ hp).mpr (hn _ hp)
  have hv : u < 1 := (hm j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj'⟩)).trans_lt
    ((div_lt_one hj').mpr hj)
  have ht := sub_pos.mpr hv
  let c := fun k => (b k - u * a k) / (1-u)
  have hc : c ∈ face (S.erase i) := by
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro k
      apply div_nonneg _ ht.le
      apply sub_nonneg.mpr
      rcases (ha.1.1 k).eq_or_lt with hk|hk
      · rw [← hk,mul_zero]
        exact hb.1.1 k
      exact (le_div_iff₀ hk).mp (hm k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩))
    · simp only [c,div_eq_mul_inv,← Finset.sum_mul,Finset.sum_sub_distrib,← Finset.mul_sum,
        hb.1.2,ha.1.2,mul_one,mul_inv_cancel₀ ht.ne']
    intro k hk
    by_cases he : k = i
    · subst k
      simp [c,u,div_mul_cancel₀ _ hp.ne']
    have ht' : k ∉ S := fun h => hk (Finset.mem_erase.mpr ⟨he,h⟩)
    simp [c,hb.2 _ ht',ha.2 _ ht']
  refine ⟨i,hs,c,hc,1-u,ht,by linarith only [hu],?_⟩
  funext k
  simp only [segmentPoint,c,mul_div_cancel₀ _ ht.ne']
  ring

end ChainOptima
