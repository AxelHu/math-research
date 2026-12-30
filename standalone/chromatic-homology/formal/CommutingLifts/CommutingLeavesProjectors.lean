module
public import CommutingLifts.CommutingLeavesTorsion

/-!
# An integral trace criterion from freely permuted projections
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace CommutingLeaves

open Finset
open scoped Classical

namespace Lattice

variable {R G : Type} [CommRing R] [Group G]
variable {A B C D E F : Lattice R G}

variable [Fintype G]

lemma null_sum {ι : Type} (s : Finset ι) (f : ι → Lin A B)
    (h : ∀ i ∈ s, Null (f i)) : Null (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact null_zero A B
  | insert i s hi ih =>
    rw [sum_insert hi]
    have hf := (h i (mem_insert_self i s)).sub
      (ih (fun j hj => h j (mem_insert_of_mem hj))).neg
    rwa [sub_neg_eq_add] at hf

lemma Null.smul {f : Lin A B} (h : Null f) (c : R) : Null (c • f) := by
  obtain ⟨t,rfl⟩ := h
  refine ⟨c • t, ?_⟩
  ext x
  simp [tr_apply, smul_sum]

lemma null_of_multiple {f : Lin A B} {m : ℕ} (hm : IsUnit (m : R))
    (h : Null (m • f)) : Null f := by
  obtain ⟨u,hu⟩ := hm
  have h' := h.smul (u⁻¹ : Rˣ).val
  rw [← Nat.cast_smul_eq_nsmul R, ← hu, smul_smul] at h'
  simpa using h'

variable {ι : Type} [MulAction G ι]

omit [Fintype G] in
/-- A free action admits an equivariant labelling by group elements. -/
theorem label_of_free (hf : ∀ (g : G) (i : ι), g • i = i → g = 1) :
    ∃ l : ι → G, ∀ g : G, ∀ i : ι, l (g • i) = g * l i := by
  let rep : ι → ι := fun i => Classical.choose (show (MulAction.orbit G i).Nonempty from
      ⟨i, MulAction.mem_orbit_self i⟩)
  have hr (i : ι) : rep i ∈ MulAction.orbit G i := Classical.choose_spec
    (show (MulAction.orbit G i).Nonempty from ⟨i,MulAction.mem_orbit_self i⟩)
  have he (g : G) (i : ι) : rep (g • i) = rep i := by
    unfold rep
    congr 1
    rw [MulAction.orbit_smul]
  have hex (i : ι) : ∃ g : G, g • rep i = i := by
    obtain ⟨g,hg⟩ := hr i
    exact ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩
  choose l hl using hex
  refine ⟨l, fun g i => ?_⟩
  apply inv_mul_eq_one.mp
  apply hf _ (rep i)
  rw [mul_smul, mul_smul, hl]
  have h := hl (g • i)
  rw [he] at h
  exact inv_smul_eq_iff.mpr h.symm

variable [Fintype ι]

theorem free_sum (P : ι → Lin A B)
    (hf : ∀ (g : G) (i : ι), g • i = i → g = 1)
    (he : ∀ g i x, P (g • i) (A.ρ g x) = B.ρ g (P i x)) :
    Null (∑ i, P i) := by
  obtain ⟨l,hl⟩ := label_of_free hf
  let t (g : G) : Lin A B := ∑ i, if l i=g then P i else 0
  have ht (g : G) (x : A.V) : B.ρ g (t 1 (A.ρ g⁻¹ x)) = t g x := by
    unfold t
    rw [LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
    conv_rhs => rw [← Equiv.sum_comp (MulAction.toPerm g)]
    refine sum_congr rfl fun i _ => ?_
    change _ = (if l (g • i) = g then P (g • i) else 0) x
    rw [hl, mul_eq_left]
    split
    next => simpa using (he g i (A.ρ g⁻¹ x)).symm
    next => simp
  refine ⟨t 1,?_⟩
  ext x
  rw [tr_apply, LinearMap.sum_apply]
  simp_rw [ht, t, LinearMap.sum_apply]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single (l i)]
  · simp
  · intro g _ hg
    simp [Ne.symm hg]
  · simp

end Lattice

end CommutingLeaves

end
end CommutingLifts
