import EntropySubgroups.Section.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Order.Cover

/-!
# Prime sections in a finite abelian group

A section consists of adjacent subgroups and a concrete quotient map.
The kernel condition is stated in the ambient group, so lifting laws
requires no choice of representatives in the quotient group.
-/

noncomputable section

open Real

namespace EntropySubgroups.Section

structure Step (G : Type*) [AddCommGroup G] where
  U : AddSubgroup G
  W : AddSubgroup G
  adjacent : U ⋖ W
  p : ℕ
  prime : p.Prime
  proj : W →+ ZMod p
  onto : Function.Surjective proj
  mem_ker : ∀ x : W, proj x = 0 ↔ x.val ∈ U

variable {G : Type*} [AddCommGroup G]

namespace Step

variable (S : Step G)

instance : NeZero S.p := ⟨S.prime.ne_zero⟩

theorem le : S.U ≤ S.W := S.adjacent.le

def a : ℝ := log (Nat.card S.U)
def b : ℝ := log (Nat.card S.W)

theorem ker_eq : S.proj.ker = S.U.addSubgroupOf S.W := by
  ext x
  exact S.mem_ker x

theorem card_W : Nat.card S.W = S.p * Nat.card S.U := by
  have hker : Nat.card S.proj.ker = Nat.card S.U := by
    rw [S.ker_eq]
    exact Nat.card_congr (AddSubgroup.addSubgroupOfEquivOfLe S.le).toEquiv
  have hquot : Nat.card (S.W ⧸ S.proj.ker) = S.p :=
    (Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective S.proj S.onto).toEquiv).trans
      (Nat.card_zmod _)
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup S.proj.ker, hquot, hker]

theorem width [Finite G] : S.b - S.a = log S.p := by
  have hp : (0 : ℝ) < S.p := by exact_mod_cast S.prime.pos
  have hu : (0 : ℝ) < Nat.card S.U := by exact_mod_cast Nat.card_pos
  rw [b, a, S.card_W, Nat.cast_mul, log_mul hp.ne' hu.ne', add_sub_cancel_right]

end Step

private theorem prime_quotient {U W : AddSubgroup G} (h : U ⋖ W) :
    Nat.Prime (Nat.card (W ⧸ U.addSubgroupOf W)) := by
  let N := U.addSubgroupOf W
  let q := QuotientAddGroup.mk' N
  have hq : Function.Surjective q := QuotientAddGroup.mk'_surjective N
  have hb : AddSubgroup.comap q ⊥ = N := by
    exact QuotientAddGroup.ker_mk' N
  apply AddCommGroup.is_simple_iff_prime_card.mp
  refine (isSimpleAddGroup_iff _).mpr ⟨QuotientAddGroup.nontrivial_iff.mpr ?_, ?_⟩
  · exact fun he => h.lt.not_ge (AddSubgroup.addSubgroupOf_eq_top.mp he)
  intro H _
  have hn : N ≤ H.comap q := by
    exact hb.ge.trans (AddSubgroup.comap_mono bot_le)
  have hl : U ≤ (H.comap q).map W.subtype := by
    have hh := AddSubgroup.map_subtype_le_map_subtype.mpr hn
    rwa [show N.map W.subtype = U from AddSubgroup.map_addSubgroupOf_eq_of_le h.le] at hh
  rcases (covBy_iff_lt_and_eq_or_eq.mp h).2 _ hl (AddSubgroup.map_subtype_le _) with he | he
  · left
    apply AddSubgroup.comap_injective hq
    rw [hb]
    exact AddSubgroup.map_subtype_inj.mp
      (he.trans (AddSubgroup.map_addSubgroupOf_eq_of_le h.le).symm)
  · right
    apply AddSubgroup.comap_injective hq
    rw [AddSubgroup.comap_top, ← AddSubgroup.map_subtype_inj,
      ← AddMonoidHom.range_eq_map, AddSubgroup.subtype_range]
    exact he

/-- Every cover of subgroups has a cyclic quotient of prime order. -/
theorem step_of_cover {U W : AddSubgroup G} (h : U ⋖ W) :
    ∃ S : Step G, S.U = U ∧ S.W = W := by
  let N := U.addSubgroupOf W
  let q := QuotientAddGroup.mk' N
  let p := Nat.card (W ⧸ N)
  have hp : p.Prime := prime_quotient h
  letI : Fact p.Prime := ⟨hp⟩
  let e : (W ⧸ N) ≃+ ZMod p :=
    (zmodAddCyclicAddEquiv (isAddCyclic_of_prime_card (p := p) rfl)).symm
  let proj := e.toAddMonoidHom.comp q
  have hproj : Function.Surjective proj := e.surjective.comp (QuotientAddGroup.mk'_surjective N)
  have hk (x : W) : proj x = 0 ↔ x.val ∈ U := by
    change e (q x) = 0 ↔ x ∈ N
    rw [← map_zero e, e.injective.eq_iff]
    exact QuotientAddGroup.eq_zero_iff x
  exact ⟨⟨U, W, h, p, hp, proj, hproj, hk⟩, rfl, rfl⟩

end EntropySubgroups.Section
