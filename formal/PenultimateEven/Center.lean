import PenultimateEven.Four
import PenultimateEven.Orders

/-! A vertex of maximum degree among the empty ones is universal.
Its neighbors induce a union of cycles. -/
open Finset PlaneDiagonals LineArrangementCutoff

namespace PenultimateEven

variable {ι : Type*} [DecidableEq ι] [Fintype ι]
variable {a : ι → ℕ} {P : Graph ι → Prop}
variable {g : Graph ι} {i j k v w : ι}

/-- Collect all the other neighbors of the center at i, keeping their
degrees fixed and all the original neighbors of i. -/
theorem Peak.collect (M : Peak a P g v) (R : Four a P) (i : ι) :
    ∃ y, P y ∧ (g v).erase i ⊆ y i ∧ g i ⊆ y i := by
  let Q := fun y : Graph ι => P y ∧ g i ⊆ y i ∧ ∀ j ∈ (g v).erase i, (y j).card = 3
  obtain ⟨y,⟨hy,hs,hdeg⟩,opt⟩ := maximize Q (fun y => (y i).card)
    ⟨g,M.mem,Subset.rfl,fun _ hm => M.three R (mem_of_mem_erase hm)⟩
  refine ⟨y,hy,?_,hs⟩
  intro j hj
  by_contra hmiss
  have hn : i ∉ y j := fun h => hmiss (R.rules.symm hy _ _ h)
  obtain ⟨z,k,hz,ex⟩ := R.move hy (hdeg j hj) (mem_erase.mp hj).1 hn
  have good : Q z := by
    refine ⟨hz,?_,fun l hl => R.keep hy hz ex hn (hdeg l hl) (mem_erase.mp hl).1⟩
    rw [ex.at_target]
    exact hs.trans (subset_insert _ _)
  have := opt z good
  rw [ex.at_target,card_insert_of_notMem hmiss] at this
  omega

theorem Peak.internal (M : Peak a P g v) (R : Four a P) (hi : i ∈ g v) :
    g i ⊆ insert v (g v) := by
  obtain ⟨y,hy,hs,hs'⟩ := M.collect R i
  have ha : a i = 0 := by
    have := R.rules.positive M.mem i
    have := M.three R hi
    omega
  have bound := M.bound y hy i ha
  have sub : insert v ((g v).erase i) ⊆ y i :=
    insert_subset (hs' (R.rules.symm M.mem _ _ hi)) hs
  have hv : v ∉ (g v).erase i := fun h => R.rules.loopless M.mem v (mem_of_mem_erase h)
  have he : insert v ((g v).erase i) = y i := by
    apply eq_of_subset_of_card_le sub
    rw [card_insert_of_notMem hv, card_erase_of_mem hi]
    omega
  rw [← he] at hs'
  exact hs'.trans (insert_subset_insert v (erase_subset _ _))

/-- While targeting w the previously processed sources remain low.
They may still be the cycle neighbors of sources awaiting their turn. -/
def Waiting (g : Graph ι) (v w : ι) : Prop :=
  w ∉ g v ∧ ∀ i ∈ g v, (g i).card = 3 ∧ w ∉ g i ∧
    ∀ k ∈ g i, k ≠ v → (g k).card = 3

theorem Four.exclude_waiting (R : Four a P) (hg : P g) (H : Waiting g v w) : False := by
  induction hn : (g v).card using Nat.strong_induction_on generalizing g with
  | h n ih =>
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (g v).card by have := R.lower hg v; omega)
    obtain ⟨hdeg,hmiss,honly⟩ := H.2 i hi
    obtain ⟨y,k,hy,ex⟩ := R.move hg hdeg (ne_of_mem_of_not_mem hi H.1) hmiss
    have hkv : k = v := by
      by_contra hn
      have ht := honly k ex.remove hn
      have := R.removed hg hy ex
      omega
    subst k
    have nextH : Waiting y v w := by
      refine ⟨?_,?_⟩
      · rw [ex.at_old]
        exact fun he => H.1 (mem_of_mem_erase he)
      intro j hj
      rw [ex.at_old] at hj
      obtain ⟨hji,hj⟩ := mem_erase.mp hj
      obtain ⟨hd,hm,hl⟩ := H.2 j hj
      rw [ex.away j hji (ne_of_mem_of_not_mem hj H.1)
        (ne_of_mem_of_not_mem hj (R.rules.loopless hg v))]
      exact ⟨hd,hm,fun l he hv => R.keep hg hy ex hmiss (hl l he hv)
        (ne_of_mem_of_not_mem he hm)⟩
    have dec : (y v).card < n := by rw [ex.at_old, ← hn]; exact card_lt_card (erase_ssubset hi)
    exact ih _ dec hy nextH rfl

theorem Peak.universal (M : Peak a P g v) (R : Four a P) (hw : w ≠ v) : w ∈ g v := by
  by_contra hn
  apply R.exclude_waiting M.mem (v := v) (w := w)
  refine ⟨hn,?_⟩
  intro i hi
  have sub := M.internal R hi
  exact ⟨M.three R hi,fun hm => hn ((mem_insert.mp (sub hm)).resolve_left hw),
    fun _ hk he => M.three R ((mem_insert.mp (sub hk)).resolve_left he)⟩

theorem Four.star (R : Four a P) (hs : 6 ≤ Fintype.card ι) :
    (∀ i, a i = 0) ∧ ∃ g v, P g ∧ (∀ j, j ≠ v → j ∈ g v) ∧
      Cycles (induced {v} g) := by
  obtain ⟨g,v,M⟩ := R.choose
  have universal : ∀ j, j ≠ v → j ∈ g v := fun _ h => M.universal R h
  refine ⟨?_,g,v,M.mem,universal,?_,?_,?_,?_⟩
  · intro i
    by_cases h : i = v
    · exact h.symm ▸ M.empty
    have := M.three R (universal i h)
    have := R.rules.positive M.mem i
    omega
  · have ho := card_outside ({v} : Finset ι)
    rw [card_singleton] at ho
    omega
  · intro i
    have hi := universal i.val (fun h => i.property (mem_singleton.mpr h))
    have sub : {v} ⊆ g i.val := singleton_subset_iff.mpr (R.rules.symm M.mem _ _ hi)
    have ct := card_induced {v} g i
    rw [inter_eq_right.mpr sub, card_singleton, M.three R hi] at ct
    omega
  · intro i hi
    exact R.rules.loopless M.mem _ (mem_induced.mp hi)
  intro i j hij
  exact mem_induced.mpr (R.rules.symm M.mem _ _ (mem_induced.mp hij))

end PenultimateEven
