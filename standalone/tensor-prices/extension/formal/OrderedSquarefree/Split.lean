module

public import OrderedSquarefree.Sylow
public import OrderedSquarefree.Coprime

@[expose] public section

/-!
# Row coordinates from complementary subgroups

The map (n,a) ↦ n a is only used as a bijection of sets. A group
homomorphism identifies two such products precisely when it
identifies both components, because the component orders are coprime.
-/

namespace OrderedPhases.Squarefree

open Subgroup

variable {I G : Type*} [Group G] {K : I → Type*} [∀ i, Group (K i)] (L : ∀ i, G →* K i)

def restrict (A : Subgroup G) (i : I) := (L i).comp A.subtype

lemma Separated.restrictTo (hs : Separated L) (A : Subgroup G) :
    Separated (restrict L A) :=
  fun x hx => Subtype.ext (hs x hx)

lemma SmallImages.restrictTo (h : SmallImages L) (A : Subgroup G) :
    SmallImages (restrict L A) := by
  intro i
  apply (h i).squarefree_of_dvd
  apply card_dvd_of_le
  rintro _ ⟨x, rfl⟩
  exact ⟨x.val, rfl⟩

variable [Finite G]

lemma splitting {p : ℕ} [fp : Fact p.Prime] (hmin : (Nat.card G).minFac = p)
    (hs : Separated L) (h : SmallImages L) (P : Sylow p G) :
    ∃ N : Subgroup G, Nat.card N < Nat.card G ∧ (Nat.card N).Coprime (Nat.card P) ∧
      N.IsComplement' (P : Subgroup G) := by
  obtain ⟨N, hn, hN, hpow⟩ := remove_prime L hs h hmin
  have hq : IsPGroup p (G ⧸ N) := by
    intro x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N x
    refine ⟨1, ?_⟩
    rw [pow_one, ← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    exact hpow g
  obtain ⟨a, ha⟩ := hq.exists_card_eq
  rw [← N.index_eq_card] at ha
  obtain ⟨b, hb⟩ := P.isPGroup.exists_card_eq
  have hc : (Nat.card N).Coprime (Nat.card P) := by
    rw [hb]
    exact ((fp.out.coprime_iff_not_dvd.mpr hN).pow_left _).symm
  have hidx : N.index = Nat.card P := by
    apply Nat.dvd_antisymm
    · have hh : N.index.Coprime (P : Subgroup G).index := by
        rw [ha]
        exact (fp.out.coprime_iff_not_dvd.mpr P.not_dvd_index).pow_left _
      apply hh.dvd_of_dvd_mul_left
      rw [index_mul_card]
      exact N.index_dvd_card
    · apply hc.symm.dvd_of_dvd_mul_left
      rw [card_mul_index]
      exact P.card_subgroup_dvd_card
  refine ⟨N, ?_, hc, isComplement'_of_coprime (by rw [← hidx, card_mul_index]) hc⟩
  have he : Nat.card N ≠ Nat.card G :=
    fun eq => hN (by rw [eq, ← hmin]; exact Nat.minFac_dvd _)
  exact lt_of_le_of_ne (Nat.le_of_dvd Nat.card_pos N.card_subgroup_dvd_card) he

omit [Finite G] in
lemma product_eq {A B : Subgroup G} (hc : (Nat.card A).Coprime (Nat.card B))
    (i : I) (x y : A × B) :
    L i (x.1.val * x.2.val) = L i (y.1.val * y.2.val) ↔
      product (restrict L A) (restrict L B) i x = product (restrict L A) (restrict L B) i y := by
  let f := restrict L A i
  let g := restrict L B i
  rw [map_mul, map_mul]
  change f x.1 * g x.2 = f y.1 * g y.2 ↔ (f x.1, g x.2) = (f y.1, g y.2)
  rw [Prod.mk.injEq]
  refine ⟨fun he => ?_, fun ⟨h1,h2⟩ => by rw [h1, h2]⟩
  have hd : f (y.1⁻¹ * x.1) = g (y.2 * x.2⁻¹) := by
    rw [map_mul, map_inv, map_mul, map_inv, inv_mul_eq_iff_eq_mul, ← mul_assoc,
      ← he, mul_inv_cancel_right]
  have ha : orderOf (f (y.1⁻¹ * x.1)) ∣ Nat.card A :=
    (orderOf_map_dvd f _).trans (orderOf_dvd_natCard _)
  have hb : orderOf (f (y.1⁻¹ * x.1)) ∣ Nat.card B := by
    rw [hd]
    exact (orderOf_map_dvd g _).trans (orderOf_dvd_natCard _)
  have ht := orderOf_eq_one_iff.mp ((hc.of_dvd ha hb).eq_one_of_dvd (dvd_refl _))
  rw [map_mul, map_inv, inv_mul_eq_one] at ht
  exact ⟨ht.symm, mul_left_cancel (ht ▸ he)⟩

omit [Finite G] in
theorem of_complement [Fintype G] {A B : Subgroup G} [Fintype A] [Fintype B]
    (hc : (Nat.card A).Coprime (Nat.card B)) (hab : A.IsComplement' B)
    (ha : CompleteTable (fun i => restrict L A i))
    (hb : CompleteTable (fun i => restrict L B i)) : CompleteTable (fun i => L i) := by
  have ht := coprime_product (restrict L A) (restrict L B) ha hb (by
    simpa only [Nat.card_eq_fintype_card] using hc)
  let e : A × B ≃ G := Equiv.ofBijective (fun x => x.1.val * x.2.val) hab
  apply ht.pullback e.symm e.symm.surjective
  intro i x y
  have he : L i (e (e.symm x)) = L i (e (e.symm y)) ↔ _ :=
    product_eq L hc i (e.symm x) (e.symm y)
  simpa only [Equiv.apply_symm_apply] using he

end OrderedPhases.Squarefree
