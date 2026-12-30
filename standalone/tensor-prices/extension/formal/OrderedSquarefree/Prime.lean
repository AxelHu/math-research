module

public import OrderedSquarefree.Split
public import OrderedTranslation.Prime

@[expose] public section

/-! # Reduction of the p-group factor to prime-order readouts -/

namespace OrderedPhases.Squarefree

open OrderedPhases.Translation

variable {I X G H : Type*} {p : ℕ} [fp : Fact p.Prime]

lemma prime_table [AddGroup X] [Fintype X] (R : I → Dual X p) :
    CompleteTable (inputs R) := by
  classical
  intro s z hz hb
  rcases s.eq_empty_or_nonempty with rfl | hs
  · obtain ⟨w, hw⟩ := arbitrary_word z hz
    exact ⟨w, fun _ h => (Finset.notMem_empty _ h).elim, hw⟩
  let : Nonempty s := hs.to_subtype
  let F := fun i : s => R i.val
  have he : z ∈ relations (inputs F) := by
    rw [mem_relations]
    exact fun i => hb.fiber i.property
  obtain ⟨w, hw, hc⟩ := prime_lifts F z he
  exact ⟨w, fun i hi => hw ⟨i,hi⟩, hc ▸ realizes_count w⟩

variable [Group G] [Group H]

lemma code (f : G →* H) (h : Nat.card f.range ∣ p) :
    ∃ a : Dual (Additive G) p, ∀ x y, f x = f y ↔ a (Additive.ofMul x) = a (Additive.ofMul y) := by
  rcases (Nat.dvd_prime fp.out).mp h with ht | ht
  · have uni := (Nat.card_eq_one_iff_unique.mp ht).1
    refine ⟨0, fun x y => iff_of_true ?_ rfl⟩
    exact congrArg f.range.subtype (uni.elim (f.rangeRestrict x) (f.rangeRestrict y))
  let c := isCyclic_of_prime_card ht
  let e := (zmodCyclicMulEquiv c).symm
  let r := ZMod.ringEquivCongr ht
  let a : Dual (Additive G) (Nat.card f.range) :=
    MonoidHom.toAdditive (e.toMonoidHom.comp f.rangeRestrict)
  refine ⟨r.toAddEquiv.toAddMonoidHom.comp a, fun x y => ?_⟩
  change f x = f y ↔ r (Multiplicative.toAdd (e (f.rangeRestrict x))) =
    r (Multiplicative.toAdd (e (f.rangeRestrict y)))
  rw [r.injective.eq_iff, Multiplicative.toAdd.injective.eq_iff, e.injective.eq_iff]
  exact ⟨fun he => Subtype.ext he, fun he => congrArg f.range.subtype he⟩

variable {K : I → Type*} [∀ i, Group (K i)] [Fintype G]

lemma prime_factor (L : ∀ i, G →* K i) (hp : IsPGroup p G) (h : SmallImages L) :
    CompleteTable (fun i => L i) := by
  have hd (i : I) : Nat.card (L i).range ∣ p := by
    have : Finite (L i).range := Finite.of_surjective _ (L i).rangeRestrict_surjective
    exact prime_size (hp.of_surjective _ (L i).rangeRestrict_surjective) (h i)
  choose a ha using fun i => code (L i) (hd i)
  exact (prime_table a).pullback Additive.ofMul Additive.ofMul.surjective ha

end OrderedPhases.Squarefree
