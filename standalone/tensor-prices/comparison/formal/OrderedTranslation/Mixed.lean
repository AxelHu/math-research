module

public import OrderedTranslation.Prime
public import OrderedTranslation.Patching

@[expose] public section

/-!
# Mixed prime alphabets

Group columns by prime and use input dilation by a Chinese remainder
selector. The index set and common alphabet may both be infinite. A
nonzero column with prime q is surjective, so only primes at most the
cardinality of X can matter.
-/

namespace OrderedPhases.Translation

private theorem selector (S : Finset ℕ) (hs : ∀ q ∈ S, q.Prime) (q : ℕ) :
    ∃ n : ℕ, q ∈ S → (n : ZMod q) = 1 ∧ ∀ t ∈ S, t ≠ q → (n : ZMod t) = 0 := by
  by_cases hq : q ∈ S
  · let : Fact q.Prime := ⟨hs q hq⟩
    let m := ∏ t ∈ S.erase q, t
    have hm : (m : ZMod q) ≠ 0 := by
      unfold m
      rw [Nat.cast_prod,Finset.prod_ne_zero_iff]
      intro t ht he
      obtain ⟨htq,htS⟩ := Finset.mem_erase.mp ht
      exact htq (((hs t htS).dvd_iff_eq (hs q hq).ne_one).mp
        ((ZMod.natCast_eq_zero_iff t q).mp he))
    refine ⟨m * ((m : ZMod q)⁻¹).val,fun _ => ⟨?_,?_⟩⟩
    · rw [Nat.cast_mul,ZMod.natCast_zmod_val,mul_inv_cancel₀ hm]
    intro t ht htq
    have hd : t ∣ m := Finset.dvd_prod_of_mem (fun a => a) (Finset.mem_erase.mpr ⟨htq,ht⟩)
    exact (ZMod.natCast_eq_zero_iff _ t).mpr (dvd_mul_of_dvd_left hd _)
  exact ⟨0,fun h => (hq h).elim⟩

variable {X J D : Type*} [AddGroup X] [Fintype X] [DecidableEq X] [DecidableEq D]

private theorem fiber_lifts (p : J → ℕ) (q : ℕ) [Fact q.Prime]
    [Nonempty {j // p j = q}] (R : ∀ j, Dual X (p j))
    (b : ∀ j, ZMod (p j) → D) (hb : ∀ j, Function.Injective (b j)) :
    Lifts (fun (j : {j // p j = q}) x => b j.val (R j.val x)) := by
  let e (j : {j // p j = q}) := ZMod.ringEquivCongr j.property
  let F (j : {j // p j = q}) :=
    (e j).toAddEquiv.toAddMonoidHom.comp (R j.val)
  let B (j : {j // p j = q}) := b j.val ∘ (e j).symm
  have hB (j : {j // p j = q}) : Function.Injective (B j) :=
    (hb j.val).comp (e j).symm.injective
  have he : (fun j x => B j (F j x)) =
      (fun (j : {j // p j = q}) x => b j.val (R j.val x)) := by
    funext j x
    exact congrArg (b j.val) ((e j).symm_apply_apply (R j.val x))
  rw [← he]
  exact prime_relabel F B hB

theorem mixed_lifts [Nonempty J] (p : J → ℕ) (hp : ∀ j, (p j).Prime)
    (R : ∀ j, Dual X (p j)) (b : ∀ j, ZMod (p j) → D)
    (hb : ∀ j, Function.Injective (b j)) :
    Lifts (fun j x => b j (R j x)) := by
  classical
  let S := (Finset.range (Fintype.card X + 1)).filter (fun q => ∃ j, p j = q)
  have hs (q : ℕ) (hq : q ∈ S) : q.Prime := by
    obtain ⟨j,rfl⟩ := (Finset.mem_filter.mp hq).2
    exact hp j
  choose m hm using selector S hs
  refine Patching.lifts _ p S (T := fun q x => m q • x) ⟨?_,?_,?_⟩ ?_
  · intro q hq j he x
    subst q
    simp only [map_nsmul,nsmul_eq_mul,(hm _ hq).1,one_mul]
  · intro q hq j hj he
    refine ⟨b j 0,fun x => ?_⟩
    simp only [map_nsmul,nsmul_eq_mul,(hm _ hq).2 _ hj he,zero_mul]
  · intro j hj
    have hz : R j = 0 := by
      by_contra hn
      let : Fact (p j).Prime := ⟨hp j⟩
      obtain ⟨y,hy⟩ := hits_one hn
      have surj : Function.Surjective (R j) := by
        intro t
        exact ⟨t.val • y,by rw [map_nsmul,nsmul_eq_mul,hy,mul_one,ZMod.natCast_zmod_val]⟩
      have bound := Fintype.card_le_of_surjective (R j) surj
      rw [ZMod.card] at bound
      exact hj (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le bound),j,rfl⟩)
    exact ⟨b j 0,fun x => by simp [hz]⟩
  intro q hq
  let : Fact q.Prime := ⟨hs q hq⟩
  have : Nonempty {j // p j = q} := by
    obtain ⟨j,hj⟩ := (Finset.mem_filter.mp hq).2
    exact ⟨⟨j,hj⟩⟩
  exact fiber_lifts p q R b hb

end OrderedPhases.Translation
