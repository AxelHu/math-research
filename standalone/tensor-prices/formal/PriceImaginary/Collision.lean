module
public import PriceImaginary.Rigid

/-!
# A collision at the interpolation boundary

One positive row has at least one partner at every site, and an extra
partner at the collision. Count these incidences by negative rows.
Each distinct polynomial can contribute at most e matches, and matching
the leading coefficient saves one. Thus a whole row must coincide.
After removing it, ordinary interpolation applies to the shorter lists.
-/

@[expose] public section

namespace PhasePrices.Imaginary

open Polynomial Finset

variable {K J H V : Type*} [Field K] [Fintype J] [Fintype H]
  [AddCommGroup V] [Module K V] {e : ℕ}

omit [Fintype J] in
private theorem max_zeros (t : J → K) (ht : Function.Injective t)
    (p : K[X]) (hp : p ≠ 0) (S : Finset J) (hS : ∀ j ∈ S, p.eval (t j) = 0) :
    #S ≤ p.natDegree := by
  by_contra! hl
  apply hp
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero p
    (ht.comp (Subtype.val_injective (p := fun j => j ∈ S)))
  · exact fun j => hS j j.property
  · simpa using hl

/-- More than twice the degree suffices for intersecting supports. -/
theorem evaluation_intersecting (t : J → K) (ht : Function.Injective t)
    (P : V → K[X]) (hp : Function.Injective P) (hd : ∀ v, (P v).natDegree ≤ e)
    (E : J → V →ₗ[K] K) (hE : ∀ j v, E j v = (P v).eval (t j))
    (hn : 2 * e < Fintype.card J) : Intersecting E := by
  intro v w h
  have hz : (P v - P 0) * (P w - P 0) = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ ht
    · intro j
      rw [eval_mul, eval_sub, eval_sub, ← hE, ← hE, ← hE, map_zero, sub_zero, sub_zero]
      exact mul_eq_zero.mpr (h j)
    · have bound (x : V) : (P x - P 0).natDegree ≤ e :=
        (natDegree_sub_le ..).trans (max_le (hd x) (hd 0))
      exact (natDegree_mul_le.trans (Nat.add_le_add (bound v) (bound w))).trans_lt
        (by omega)
  exact (mul_eq_zero.mp hz).imp (fun he => hp (sub_eq_zero.mp he))
    (fun he => hp (sub_eq_zero.mp he))

private theorem common_row (t : J → K) (ht : Function.Injective t)
    (p : K[X]) (q : H → K[X]) (hd : p.natDegree ≤ e)
    (hq : ∀ i, (q i).natDegree ≤ e)
    (hn : Fintype.card H * e ≤ Fintype.card J + 1)
    (hinf : Fintype.card J < Fintype.card H * e → ∃ i, p.coeff e = (q i).coeff e)
    (hall : ∀ j, ∃ i, p.eval (t j) = (q i).eval (t j))
    (hextra : ∃ j i l, i ≠ l ∧ p.eval (t j) = (q i).eval (t j) ∧
      p.eval (t j) = (q l).eval (t j)) :
    ∃ i, p = q i := by
  classical
  by_contra! hneq
  let C (j : J) (i : H) := p.eval (t j) = (q i).eval (t j)
  let R (j : J) := (univ : Finset H).filter (C j)
  let S (i : H) := (univ : Finset J).filter (fun j => C j i)
  have total : ∑ j, #(R j) = ∑ i, #(S i) := by
    have he : ∑ j, ∑ i, (if C j i then 1 else (0 : ℕ)) =
        ∑ i, ∑ j, if C j i then 1 else 0 := sum_comm
    simpa [sum_boole, R, S] using he
  obtain ⟨j, i, l, hil, hi, hl⟩ := hextra
  have hlower : ∑ _ : J, (1 : ℕ) < ∑ j, #(R j) := by
    apply sum_lt_sum
    · intro m _
      obtain ⟨i, hi⟩ := hall m
      exact card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
    · exact ⟨j, mem_univ _, one_lt_card.mpr
        ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩, l, mem_filter.mpr ⟨mem_univ _, hl⟩, hil⟩⟩
  rw [sum_const, card_univ, smul_eq_mul, mul_one, total] at hlower
  have hbound (i : H) : #(S i) ≤ (p - q i).natDegree := by
    apply max_zeros t ht _ (sub_ne_zero.mpr (hneq i))
    intro m hm
    rw [eval_sub, sub_eq_zero]
    exact (mem_filter.mp hm).2
  have hdeg (i : H) : (p - q i).natDegree ≤ e :=
    (natDegree_sub_le ..).trans (max_le hd (hq i))
  have hle (i : H) (_ : i ∈ univ) : #(S i) ≤ e := (hbound i).trans (hdeg i)
  have hu := sum_le_sum hle
  rw [sum_const, card_univ, smul_eq_mul] at hu
  obtain ⟨m, hm⟩ := hinf (hlower.trans_le hu)
  have hl : #(S m) < e := by
    apply (hbound m).trans_lt
    refine lt_of_le_of_ne (hdeg _) fun he => ?_
    have h₀ := leadingCoeff_ne_zero.mpr (sub_ne_zero.mpr (hneq m))
    rw [← coeff_natDegree, he, coeff_sub, hm, sub_self] at h₀
    exact h₀ rfl
  have hu' := sum_lt_sum hle ⟨m, mem_univ _, hl⟩
  rw [sum_const, card_univ, smul_eq_mul] at hu'
  omega

/-- A single collision forces exact equality as multisets. The leading
coefficient hypothesis is vacuous for a full list of e k finite points. -/
theorem matched_collision (t : J → K) (ht : Function.Injective t)
    (P Q : H → K[X]) (hd : ∀ i, (P i).natDegree ≤ e) (hq : ∀ i, (Q i).natDegree ≤ e)
    (hn : Fintype.card H * e ≤ Fintype.card J + 1)
    (hshort : (Fintype.card H - 1) * e < Fintype.card J)
    (hinf : Fintype.card J < Fintype.card H * e → ∀ i, ∃ l, (P i).coeff e = (Q l).coeff e)
    (π : J → Equiv.Perm H)
    (hp : ∀ j i, (P i).eval (t j) = (Q (π j i)).eval (t j))
    (j : J) (i l : H) (hil : i ≠ l) (hcol : (P i).eval (t j) = (P l).eval (t j)) :
    univ.val.map P = univ.val.map Q := by
  obtain ⟨m, hm⟩ := common_row t ht (P i) Q (hd i) hq hn (fun h => hinf h i)
    (fun a => ⟨π a i, hp a i⟩)
    ⟨j, π j i, π j l, (π j).injective.ne hil, hp j i, hcol.trans (hp j l)⟩
  have hmult (a : J) : (univ.val.map P).map (eval (t a)) =
      (univ.val.map Q).map (eval (t a)) := by
    have hval : (univ : Finset H).val.map (π a) = univ.val :=
      congrArg Finset.val (map_univ_equiv (π a))
    have he : eval (t a) ∘ P = (eval (t a) ∘ Q) ∘ π a := funext (hp a)
    rw [Multiset.map_map, Multiset.map_map, he, ← Multiset.map_map, hval]
  have h₁ : P i ∈ univ.val.map P := Multiset.mem_map_of_mem _ (mem_univ i)
  have h₂ : P i ∈ univ.val.map Q := hm.symm ▸ Multiset.mem_map_of_mem _ (mem_univ m)
  obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem h₁
  obtain ⟨u, hu⟩ := Multiset.exists_cons_of_mem h₂
  have hcard₁ := congrArg Multiset.card hs
  have hcard₂ := congrArg Multiset.card hu
  simp only [Multiset.card_map, card_val, card_univ, Multiset.card_cons] at hcard₁ hcard₂
  have he : s = u := by
    apply matched_exact (e := e) ht
    · intro p h
      have h' : p ∈ univ.val.map P := hs.symm ▸ Multiset.mem_cons.mpr (.inr h)
      obtain ⟨b, _, rfl⟩ := Multiset.mem_map.mp h'
      exact hd b
    · intro p h
      have h' : p ∈ univ.val.map Q := hu.symm ▸ Multiset.mem_cons.mpr (.inr h)
      obtain ⟨b, _, rfl⟩ := Multiset.mem_map.mp h'
      exact hq b
    · omega
    · rwa [show u.card = Fintype.card H - 1 by omega]
    · intro a
      simpa only [hs, hu, Multiset.map_cons, Multiset.cons_inj_right] using hmult a
  rw [hs, hu, he]

/-- The collision hypothesis needed for the rigidity lemma follows from
evaluation, with just one additional leading coefficient if required. -/
theorem evaluation_collision (t : J → K) (ht : Function.Injective t)
    (P : V → K[X]) (hP : Function.Injective P) (hd : ∀ v, (P v).natDegree ≤ e)
    (E : J → V →ₗ[K] K) (hE : ∀ j v, E j v = (P v).eval (t j))
    (hn : Fintype.card H * e ≤ Fintype.card J + 1)
    (hshort : (Fintype.card H - 1) * e < Fintype.card J)
    (π : J → Equiv.Perm H)
    (hinf : Fintype.card J < Fintype.card H * e →
      ∀ x y, Paired E π x y → ∀ i, ∃ l, (P (x i)).coeff e = (P (y l)).coeff e)
    (T : V →ₗ[K] K) : CollisionTest E π T := by
  intro x y hp j i l hil hcol
  rw [hE, hE] at hcol
  have he := matched_collision t ht (P ∘ x) (P ∘ y) (fun a => hd (x a)) (fun a => hd (y a))
    hn hshort (fun h => hinf h x y hp) π
    (fun j i => by simpa only [Function.comp_apply, ← hE] using hp j i) j i l hil hcol
  rw [← Multiset.map_map, ← Multiset.map_map] at he
  have hm := Multiset.map_injective hP he
  have hs := congrArg (fun S => (Multiset.map (fun v => T v ^ 2) S).sum) hm
  simpa only [Multiset.map_map, sum_map_val, Function.comp_apply, squares] using hs

end PhasePrices.Imaginary
