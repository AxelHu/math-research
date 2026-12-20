import ChainSpectra.Rank
import ChainSpectra.NaturalSum

/-! An upper bound for the rank of a point in a Cartesian product. -/

open Order Set Topology
namespace ChainSpectra

universe u

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [T1Space X] [T1Space Y] {K : Set X} {L : Set Y}

theorem product_ceiling (hc : IsClosed K) (hd : IsClosed L) (a b : Ordinal.{u}) :
    ∀ x y, AtRank K x a → AtRank L y b →
      (x,y) ∉ tower (K ×ˢ L) (succ (nsum a b)) := by
  revert b
  induction a using Ordinal.lt_wf.induction with
  | h a ia =>
    intro b
    induction b using Ordinal.lt_wf.induction with
    | h b ib =>
      intro x y hx hy ht
      rw [tower_succ (hc.prod hd)] at ht
      obtain ⟨U,hU,hu⟩ := hx.near hc
      obtain ⟨V,hV,hv⟩ := hy.near hd
      obtain ⟨⟨p,q⟩,hm,hr,hne⟩ := derived_near.mp ht _ (prod_mem_nhds hU hV)
      obtain ⟨hpk,hql⟩ := tower_subset _ _ hr
      by_cases hp : p = x
      · subst p
        have hq : q ≠ y := fun e => hne (Prod.ext rfl e)
        obtain ⟨j,hj,hq'⟩ := hv q hm.2 hql hq
        exact ib j hj x q hx hq'
          (tower_anti _ (succ_le_of_lt (nsum_strict_right a hj)) hr)
      · obtain ⟨i,hi,hp'⟩ := hu p hm.1 hpk hp
        obtain ⟨j,hj,hq'⟩ : ∃ j ≤ b, AtRank L q j := by
          by_cases hq : q = y
          · exact ⟨b,le_rfl,hq.symm ▸ hy⟩
          obtain ⟨j,hj,hq'⟩ := hv q hm.2 hql hq
          exact ⟨j,hj.le,hq'⟩
        have lt : nsum i j < nsum a b :=
          lt_of_lt_of_le (nsum_strict_left j hi) ((nsum_strict_right a).monotone hj)
        exact ia i hi j p q hp' hq' (tower_anti _ (succ_le_of_lt lt) hr)

end ChainSpectra
