module

public import OrderedSquarefree.Prime

@[expose] public section

/-!
# Squarefree image orders suffice

The joint image removes duplicate rows. On the separated input,
split off a Sylow subgroup at the smallest prime and induct on
the complementary subgroup. The product lemma is applied through
a row bijection, without any direct-product assumption on the group.
-/

namespace OrderedPhases.Squarefree

variable {I G : Type*} [Group G] [Fintype G] {K : I → Type*} [∀ i, Group (K i)]

theorem separated_table (L : ∀ i, G →* K i) (hs : Separated L) (h : SmallImages L) :
    CompleteTable (fun i => L i) := by
  classical
  induction eqn : Nat.card G using Nat.strong_induction_on generalizing G with
  | ind n ih =>
    by_cases hn : n = 1
    · have hp : IsPGroup 2 G := IsPGroup.iff_card.mpr ⟨0, by rw [eqn, hn, pow_zero]⟩
      exact prime_factor L hp h
    let p := n.minFac
    have : Fact p.Prime := ⟨Nat.minFac_prime hn⟩
    let P := Classical.choice (inferInstance : Nonempty (Sylow p G))
    obtain ⟨N, hlt, hc, he⟩ := splitting L (by rw [eqn]) hs h P
    let : Fintype N := Fintype.ofFinite _
    let : Fintype P := Fintype.ofFinite _
    apply of_complement L hc he
    · apply ih (Nat.card N) (hlt.trans_eq eqn) (restrict L N)
      · exact hs.restrictTo L N
      · exact h.restrictTo L N
      · rfl
    exact prime_factor _ P.isPGroup (h.restrictTo L _)

def joint (L : ∀ i, G →* K i) : G →* (∀ i, K i) := MonoidHom.pi L

def coordinate (L : ∀ i, G →* K i) (i : I) : (joint L).range →* K i where
  toFun x := x.val i
  map_one' := rfl
  map_mul' _ _ := rfl

theorem complete (L : ∀ i, G →* K i) (h : SmallImages L) :
    CompleteTable (fun i => L i) := by
  classical
  let : Fintype (joint L).range := Fintype.ofSurjective _
    (joint L).rangeRestrict_surjective
  have hs : Separated (coordinate L) := by
    intro x hx
    exact Subtype.ext (funext hx)
  have ht : SmallImages (coordinate L) := by
    intro i
    apply (h i).squarefree_of_dvd
    apply Subgroup.card_dvd_of_le
    rintro _ ⟨⟨_, y, rfl⟩, rfl⟩
    exact ⟨y, rfl⟩
  exact (separated_table _ hs ht).pullback (joint L).rangeRestrict
    (joint L).rangeRestrict_surjective (fun _ _ _ => Iff.rfl)

end OrderedPhases.Squarefree
