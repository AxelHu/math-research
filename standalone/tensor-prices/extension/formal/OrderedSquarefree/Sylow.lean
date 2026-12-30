module

public import Mathlib.GroupTheory.Transfer
public import Mathlib.Data.Nat.Squarefree

@[expose] public section

/-!
# Removing the smallest prime from squarefree images

The transfer used below is Burnside's normal complement theorem
in each *image group*. The input itself need not have squarefree
order. Joint injectivity excludes residual p-torsion in the
intersection of the inverse images of those complements.
-/

namespace OrderedPhases.Squarefree

open Subgroup

variable {p : ℕ} [fp : Fact p.Prime]

lemma squarefree_power {n : ℕ} (h : _root_.Squarefree (p^n)) : p^n ∣ p := by
  by_cases hn : n = 0
  · simp [hn]
  rw [((Nat.squarefree_pow_iff fp.out.ne_one hn).mp h).2, pow_one]

lemma prime_size {A : Type*} [Group A] [Finite A] (hp : IsPGroup p A)
    (h : _root_.Squarefree (Nat.card A)) : Nat.card A ∣ p := by
  obtain ⟨n, hn⟩ := hp.exists_card_eq
  rw [hn] at h ⊢
  exact squarefree_power h

variable {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]

lemma image_complement {n : ℕ} (h : _root_.Squarefree (Nat.card H)) (hd : Nat.card H ∣ n)
    (hmin : n.minFac = p) :
    ∃ N : Subgroup H, N.Normal ∧ (¬ p ∣ Nat.card N) ∧ ∀ x : H, x^p ∈ N := by
  by_cases hp : p ∣ Nat.card H
  · have hne : Nat.card H ≠ 1 := fun he => fp.out.not_dvd_one (he ▸ hp)
    have hmin' : (Nat.card H).minFac = p := by
      refine le_antisymm (Nat.minFac_le_of_dvd fp.out.two_le hp) ?_
      rw [← hmin]
      exact Nat.minFac_le_of_dvd (Nat.minFac_prime hne).two_le ((Nat.minFac_dvd _).trans hd)
    let P := Classical.choice (inferInstance : Nonempty (Sylow p H))
    have hc := prime_size P.isPGroup (h.squarefree_of_dvd P.card_subgroup_dvd_card)
    have hn := (isCyclic_of_card_dvd_prime hc).normalizer_le_centralizer hmin'
    let t := MonoidHom.transferSylow P hn
    refine ⟨t.ker, inferInstance, MonoidHom.not_dvd_card_ker_transferSylow P hn, fun x => ?_⟩
    rw [MonoidHom.mem_ker, map_pow]
    exact orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_natCard (t x)).trans hc)
  exact ⟨⊤, inferInstance, by simpa using hp, fun _ => mem_top _⟩

lemma no_torsion {A : Type*} [Group A] [Finite A] (h : ¬ p ∣ Nat.card A)
    {x : A} (hx : x^p = 1) : x = 1 := by
  by_contra hn
  exact h ((orderOf_eq_prime_iff.mpr ⟨hx, hn⟩) ▸ orderOf_dvd_natCard x)

variable {I : Type*} {K : I → Type*} [∀ i, Group (K i)]

def Separated (L : ∀ i, G →* K i) : Prop := ∀ x : G, (∀ i, L i x = 1) → x = 1

def SmallImages (L : ∀ i, G →* K i) : Prop :=
  ∀ i, _root_.Squarefree (Nat.card (L i).range)

lemma remove_prime (L : ∀ i, G →* K i) (hs : Separated L) (h : SmallImages L)
    (hmin : (Nat.card G).minFac = p) :
    ∃ N : Subgroup G, N.Normal ∧ (¬ p ∣ Nat.card N) ∧ ∀ x : G, x^p ∈ N := by
  have hfin (i : I) : Finite (L i).range :=
    Finite.of_surjective _ (L i).rangeRestrict_surjective
  choose S hnorm hcard hpow using
    fun i => image_complement (h i) (card_range_dvd (L i)) hmin
  let N := ⨅ i, (S i).comap (L i).rangeRestrict
  have hn (x : G) : x ∈ N ↔ ∀ i, (L i).rangeRestrict x ∈ S i := by
    simp only [N, mem_iInf, mem_comap]
  refine ⟨N, normal_iInf_normal fun i => inferInstance, ?_, ?_⟩
  · intro hd
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := N) p hd
    obtain ⟨hx', hne⟩ := orderOf_eq_prime_iff.mp hx
    apply hne
    apply Subtype.ext
    apply hs
    intro i
    let u : S i := ⟨(L i).rangeRestrict x, (hn x).mp x.property i⟩
    have hu : u^p = 1 := by
      apply Subtype.ext
      exact (map_pow (L i).rangeRestrict x.val p).symm.trans
        ((congrArg (L i).rangeRestrict (congrArg N.subtype hx')).trans (map_one _))
    exact congrArg (L i).range.subtype (congrArg (S i).subtype (no_torsion (hcard i) hu))
  · intro x
    exact (hn _).mpr fun i => by rw [map_pow]; exact hpow _ _

end OrderedPhases.Squarefree
