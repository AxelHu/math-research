import PlaneDiagonals.Top
import PlaneDiagonals.Cutoff

/-! All prescribed cliques and the two one-dimensional cases. -/
open Finset LineArrangementCutoff

namespace PlaneDiagonals

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {h s : ℕ} {a : ι → ℕ} {P : Graph ι → Prop} {S : ℤ}

theorem Top.first (T : Top a P h s S) : ∃ H, H.card = h ∧ Clique a P H := by
  apply T.rules.clique T.total
  intro i hi
  have eq : balance (2 * h + s) (Fintype.card ι) S i =
      balance (2 * h + s) (Fintype.card ι) S h +
        ((h : ℤ) - i) * ((h : ℤ) - i + s + 1) := by
    unfold balance
    push_cast
    ring
  have hp : 2 ≤ s := by rcases T.size with he | ⟨he, _⟩ <;> omega
  rw [eq, T.budget]
  exact add_pos (by omega) (mul_pos (by omega) (by omega))

omit [Fintype ι] [DecidableEq ι] in
theorem Clique.sub {H K : Finset ι} (C : Clique a P H) (h : K ⊆ H) : Clique a P K := by
  obtain ⟨h0, g, hg, h1⟩ := C
  exact ⟨fun i hi => h0 i (h hi), g, hg, fun i hi j hj => h1 i (h hi) j (h hj)⟩

theorem Top.within (T : Top a P h s S) (B : Finset ι) (hb : B.card = h + 1) :
    ∃ H, H.card = h ∧ Clique a P H ∧ ∃ c : Outside H, B = insert c.val H := by
  classical
  let pool := univ.filter fun H : Finset ι => H.card = h ∧ Clique a P H
  obtain ⟨K, hk⟩ := T.first
  have hne : pool.Nonempty := ⟨K, mem_filter.mpr ⟨mem_univ _, hk⟩⟩
  obtain ⟨H, hH, hmax⟩ := exists_max_image pool (fun A => (A ∩ B).card) hne
  obtain ⟨hn, C⟩ := (mem_filter.mp hH).2
  obtain ⟨c, hc, hc'⟩ := not_subset.mp (show ¬ B ⊆ H from fun u => by
    have := card_le_card u
    omega)
  let c' : Outside H := ⟨c, hc'⟩
  have he : H ⊆ B := by
    by_contra hno
    obtain ⟨v, hv, hv'⟩ := not_subset.mp hno
    let A := (insert c H).erase v
    have hcv : c ≠ v := ne_of_mem_of_not_mem hc hv'
    have ha : A.card = h := by
      unfold A
      rw [card_erase_of_mem (mem_insert_of_mem hv),
        card_insert_of_notMem hc', hn, Nat.add_sub_cancel]
    have ha' := (T.support C hn).2.1 c'
    have hm : A ∈ pool := mem_filter.mpr
      ⟨mem_univ _, ha, ha'.sub (erase_subset _ _)⟩
    have strict : H ∩ B ⊂ A ∩ B := by
      refine ⟨?_, ?_⟩
      · intro j hj
        obtain ⟨hj, hj'⟩ := mem_inter.mp hj
        exact mem_inter.mpr ⟨mem_erase.mpr ⟨ne_of_mem_of_not_mem hj' hv',
          mem_insert_of_mem hj⟩, hj'⟩
      intro hsub
      have hca : c ∈ A := mem_erase.mpr ⟨hcv, mem_insert_self _ _⟩
      exact hc' (mem_inter.mp (hsub (mem_inter.mpr ⟨hca, hc⟩))).1
    exact (not_lt.mpr (hmax A hm)) (card_lt_card strict)
  refine ⟨H, hn, C, c', ?_⟩
  symm
  exact eq_of_subset_of_card_le (insert_subset hc he) (by rw [card_insert_of_notMem hc', hn, hb])

theorem Top.all (T : Top a P h s S) :
    (∀ i, a i = 0) ∧ (∀ B : Finset ι, B.card = h + 1 → ∀ g, UnionStars s B g → P g) := by
  obtain ⟨K, hk, C⟩ := T.first
  refine ⟨(T.support C hk).1, ?_⟩
  intro B hB
  obtain ⟨H, hh, hH, c, rfl⟩ := T.within B hB
  exact (T.support hH hh).2.2 c

end PlaneDiagonals
