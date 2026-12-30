module
public import PriceChain.Copies

@[expose] public section

/-!
# Even powers over a finite field

A finite field element is a sum of two squares. The same two by two
similarity turns an even number of copies of any family of forms
into its nonzero scalar multiple, in every characteristic.
-/

namespace PhasePrices.Chain

noncomputable section
open Finset Module Submodule

variable {K E I J : Type*} [Field K] [AddCommGroup E] [Module K E]

lemma two_squares [Finite K] (ν : K) : ∃ a b : K, a^2 + b^2 = ν := by
  classical
  let _ := Fintype.ofFinite K
  let S := univ.image (fun t : K => t^2)
  choose r hr using fun x : S => (mem_image.mp x.property).imp (fun _ h => h.2)
  let A := univ.image r
  let B := univ.image (fun x => -(r x))
  have ha : A.card ≤ S.card := by
    simpa [A] using (card_image_le (s := univ) (f := r))
  have hb : B.card ≤ S.card := by
    simpa [B] using (card_image_le (s := univ) (f := fun x => -(r x)))
  have hc : A ∪ B = univ := by
    apply eq_univ_of_forall
    intro x
    let i : S := ⟨x^2,mem_image.mpr ⟨x,mem_univ _,rfl⟩⟩
    have hh : x^2 = (r i)^2 := (hr i).symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with h | h
    · exact mem_union.mpr (Or.inl (mem_image.mpr ⟨i,mem_univ _,h.symm⟩))
    exact mem_union.mpr (Or.inr (mem_image.mpr ⟨i,mem_univ _,h.symm⟩))
  have hd : 0 < (A ∩ B).card := by
    let i : S := ⟨0,mem_image.mpr ⟨0,mem_univ _,by simp⟩⟩
    have hr0 : r i = 0 := sq_eq_zero_iff.mp (hr i)
    exact card_pos.mpr ⟨0,mem_inter.mpr ⟨mem_image.mpr ⟨i,mem_univ _,hr0⟩,
      mem_image.mpr ⟨i,mem_univ _,by simp [hr0]⟩⟩⟩
  let T := S.image (fun x => ν-x)
  have he : T.card = S.card := card_image_of_injective _ (fun _ _ h => sub_right_injective h)
  have hf : 0 < (S ∩ T).card := by
    have h1 := card_union_add_card_inter A B
    rw [hc,card_univ] at h1
    have h2 := card_union_add_card_inter S T
    have h3 := card_le_univ (S ∪ T)
    omega
  obtain ⟨x,hx⟩ := card_pos.mp hf
  obtain ⟨y,hy,he'⟩ := mem_image.mp (mem_inter.mp hx).2
  obtain ⟨a,_,ha'⟩ := mem_image.mp (mem_inter.mp hx).1
  obtain ⟨b,_,hb'⟩ := mem_image.mp hy
  exact ⟨a,b,by rw [ha',hb',← he',sub_add_cancel]⟩

def rotation (J E : Type*) [AddCommGroup E] [Module K E] (a b : K) :
    End K ((J ⊕ J) → E) where
  toFun f := Sum.elim (fun j => a • f (.inl j) + b • f (.inr j))
    (fun j => b • f (.inl j) - a • f (.inr j))
  map_add' f g := by
    funext j
    cases j <;> simp [smul_add] <;> abel
  map_smul' c f := by
    funext j
    cases j <;> simp [smul_add,smul_sub,smul_comm _ c]

lemma rotation_square (a b : K) (f : (J ⊕ J) → E) :
    rotation J E a b (rotation J E a b f) = (a^2 + b^2) • f := by
  funext j
  cases j <;> simp [rotation,smul_add,smul_sub,add_smul,smul_smul,sq,mul_comm b a]
  abel

def rotate (J E : Type*) [AddCommGroup E] [Module K E] (a b : K) (h : a^2+b^2 ≠ 0) :
    ((J ⊕ J) → E) ≃ₗ[K] ((J ⊕ J) → E) where
  toLinearMap := rotation J E a b
  invFun f := (a^2+b^2)⁻¹ • rotation J E a b f
  left_inv f := by
    change (a^2+b^2)⁻¹ • rotation J E a b (rotation J E a b f) = f
    rw [rotation_square,inv_smul_smul₀ h]
  right_inv f := by
    change rotation J E a b ((a^2+b^2)⁻¹ • rotation J E a b f) = f
    rw [map_smul,rotation_square,inv_smul_smul₀ h]

variable [Fintype I] [Fintype J]

theorem pair_scale (J : Type*) [Fintype J] (A : Series K E)
    (a b : K) (h : a^2+b^2 ≠ 0) :
    Equivalent (copies (J ⊕ J) ((a^2+b^2) • A)) (copies (J ⊕ J) A) := by
  refine ⟨rotate J E a b h,fun k x y => ?_⟩
  rw [copies_apply,copies_apply,Fintype.sum_sum_type,Fintype.sum_sum_type,
    ← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  change A k (a • x (.inl j) + b • x (.inr j)) (a • y (.inl j) + b • y (.inr j)) +
      A k (b • x (.inl j) - a • x (.inr j)) (b • y (.inl j) - a • y (.inr j)) =
    (a^2+b^2) * A k (x (.inl j)) (y (.inl j)) + (a^2+b^2) * A k (x (.inr j)) (y (.inr j))
  simp only [map_add,map_sub,map_smul,LinearMap.add_apply,LinearMap.sub_apply,
    LinearMap.smul_apply,smul_eq_mul]
  ring

theorem copies_reindex (e : J ≃ I) (A : Series K E) :
    Equivalent (copies I A) (copies J A) := by
  refine ⟨(LinearEquiv.piCongrLeft K (fun _ => E) e).symm,fun i x y => ?_⟩
  exact e.sum_comp (fun k => A i (x k) (y k))

theorem even_scale [Finite K] (A : Series K E) {ν : K} (hn : ν ≠ 0)
    (he : Even (Fintype.card I)) :
    Equivalent (copies I A) (copies I (ν • A)) := by
  obtain ⟨a,b,rfl⟩ := two_squares ν
  obtain ⟨m,hm⟩ := he
  let e : (Fin m ⊕ Fin m) ≃ I := Fintype.equivOfCardEq (by simp [hm])
  exact (copies_reindex e A).trans ((pair_scale _ A a b hn).symm.trans (copies_reindex e _).symm)

end
end PhasePrices.Chain
