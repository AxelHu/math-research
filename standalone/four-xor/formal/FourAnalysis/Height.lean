module

public import FourAnalysis.SmallLifts

@[expose] public section

/-!
# Prime-power layers with the sharp height cost

An element of prime-power order is retained only when its image enlarges
the generated subgroup of the quotient. Traversing the orders upwards
keeps the lifts compatible with the order of every cyclic summand.
-/

namespace FourAnalysis.Inversion

noncomputable section
open Finset
open scoped BigOperators ComplexConjugate


open scoped Classical

variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
   {p i : ℕ}

private lemma increase {H K : AddSubgroup Y} [Fintype Y] (hp : p.Prime)
    (h : H ≤ K) (y : Y) (hy : y ∈ K) (ho : p^i • y = 0) (hn : y ∉ H) :
    Nat.card H * p ≤ Nat.card K := by
  let L := H.addSubgroupOf K
  let u : K := ⟨y,hy⟩
  let z : K ⧸ L := ↑u
  have hz : z ≠ 0 := fun h => hn ((QuotientAddGroup.eq_zero_iff u).mp h)
  have hpow : p^i • z = 0 := by
    rw [show z = (↑u : K ⧸ L) from rfl, ← QuotientAddGroup.mk_nsmul]
    have hu : p^i • u = 0 := Subtype.ext ho
    rw [hu]
    exact (QuotientAddGroup.mk_zero L)
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hp).mp (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hpow)
  have hk' : 1 ≤ k := by
    by_contra! hn
    have := addOrderOf_nsmul_eq_zero z
    rw [hk, Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hn), pow_zero, one_smul] at this
    exact hz this
  have hcard : p ≤ L.index := by
    rw [AddSubgroup.index_eq_card]
    have hc : p ≤ addOrderOf z := by
      rw [hk]
      exact (pow_one p).symm.le.trans (Nat.pow_le_pow_right hp.pos hk')
    exact hc.trans (Nat.le_of_dvd Nat.card_pos (addOrderOf_dvd_natCard z))
  have he : Nat.card L = Nat.card H :=
    Nat.card_congr (AddSubgroup.addSubgroupOfEquivOfLe h).toEquiv
  rw [← he, mul_comm]
  exact (Nat.mul_le_mul_right _ hcard).trans (L.index_mul_card.le)

private def Ready (H : AddSubgroup X) (b : ℕ) : Prop :=
  ∀ q j : ℕ, q.Prime → b ≤ q^j → ∀ y ∈ H,
    ∃ z ∈ H, q^j • z = 0 ∧ ∃ n : ℕ, n.Coprime q ∧ n • (y-z) = 0

private lemma ready_join {H : AddSubgroup X} {b : ℕ}
    (hr : Ready H b) (hp : p.Prime) (h : p^i ≤ b)
    (x : X) (hx : p^i • x = 0) : Ready (H ⊔ AddSubgroup.zmultiples x) b := by
  intro q j hq hj y hy
  obtain ⟨a, ha, u, hu, rfl⟩ := AddSubgroup.mem_sup.mp hy
  obtain ⟨s, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hu
  obtain ⟨z,hz,ho,n,hn,he⟩ := hr q j hq hj a ha
  by_cases hpq : p = q
  · subst q
    have hpow : p^j • x = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp
      ((addOrderOf_dvd_iff_nsmul_eq_zero.mpr hx).trans
        (Nat.pow_dvd_pow p ((Nat.pow_le_pow_iff_right hp.one_lt).mp (h.trans hj))))
    refine ⟨z + s • x, AddSubgroup.mem_sup.mpr ⟨_,hz,_,hu,rfl⟩, ?_, n,hn, ?_⟩
    · rw [smul_add, ho, smul_comm, hpow, smul_zero, add_zero]
    · rwa [add_sub_add_right_eq_sub]
  have hc : (p^i).Coprime q :=
    (Nat.coprime_primes hp hq).mpr hpq |>.pow_left _
  refine ⟨z, (show H ≤ H ⊔ AddSubgroup.zmultiples x from le_sup_left) hz, ho,
    n * p^i, hn.mul_left hc, ?_⟩
  rw [add_sub_right_comm, smul_add, mul_smul, smul_comm n, he, smul_zero, zero_add,
    mul_smul, smul_comm (p^i) s, hx, smul_zero, smul_zero]

private lemma ready_lift {H : AddSubgroup X} {b : ℕ}
    (hr : Ready H b) (hp : p.Prime) (h : b ≤ p^i)
    (π : X →+ Y) (x : X) (hx : p^i • x = 0) (hx' : π x ∈ H.map π) :
    ∃ z ∈ H, p^i • z = 0 ∧ π z = π x := by
  obtain ⟨y, hy, hπ⟩ := AddSubgroup.mem_map.mp hx'
  obtain ⟨z,hz,ho,n,hn,he⟩ := hr p i hp h y hy
  refine ⟨z,hz,ho,?_⟩
  have hd : addOrderOf (π (y-z)) ∣ n :=
    addOrderOf_dvd_iff_nsmul_eq_zero.mpr (by rw [← map_nsmul, he, map_zero])
  have hd' : addOrderOf (π (y-z)) ∣ p^i :=
    addOrderOf_dvd_iff_nsmul_eq_zero.mpr (by
      rw [map_sub, hπ, smul_sub, ← map_nsmul, ← map_nsmul, hx, ho, sub_self])
  have hu := Nat.dvd_gcd hd hd'
  rw [(hn.pow_right i).gcd_eq_one] at hu
  have := addOrderOf_nsmul_eq_zero (π (y-z))
  rw [Nat.eq_one_of_dvd_one hu, one_smul, map_sub, hπ, sub_eq_zero] at this
  exact this.symm


variable [Fintype X] [Fintype Y] {m d : ℕ}

private lemma by_order (π : X →+ Y) (hd : Height m d) (b : ℕ) :
    ∃ H : AddSubgroup X, Ready H b ∧ Nat.card H ≤ Nat.card (H.map π)^d ∧
      ∀ p i : ℕ, p.Prime → p^i ∣ m → p^i ≤ b → ∀ x : X, p^i • x = 0 →
        ∃ y ∈ H, p^i • y = 0 ∧ π y = π x := by
  induction b with
  | zero =>
    refine ⟨⊥, ?_, by simp, ?_⟩
    · intro q j _ _ y hy
      refine ⟨0, zero_mem _, smul_zero _, 1, Nat.coprime_one_left _, ?_⟩
      rw [AddSubgroup.mem_bot.mp hy, sub_zero, smul_zero]
    · intro p i hp _ hi
      exact (not_lt_of_ge hi (pow_pos hp.pos _)).elim
  | succ b ih =>
    obtain ⟨L, hL, hc, hl⟩ := ih
    let P (H : AddSubgroup X) :=
      L ≤ H ∧ Ready H (b+1) ∧ Nat.card H ≤ Nat.card (H.map π)^d
    have hne : (univ.filter P).Nonempty := by
      refine ⟨L, mem_filter.mpr ⟨mem_univ _, le_rfl, ?_, hc⟩⟩
      intro q j hq hj
      exact hL q j hq ((Nat.le_succ _).trans hj)
    obtain ⟨H,hmem,hmax⟩ := exists_max_image _ (fun H => Nat.card (H.map π)) hne
    obtain ⟨hle, hr, hsize⟩ := (mem_filter.mp hmem).2
    refine ⟨H,hr,hsize,?_⟩
    intro p i hp hm h x hx
    rcases h.eq_or_lt with he|hlt
    · apply ready_lift hr hp he.ge π x hx
      by_contra hn
      let K := H ⊔ AddSubgroup.zmultiples x
      have hHK : H.map π ≤ K.map π := AddSubgroup.map_mono le_sup_left
      have hKx : π x ∈ K.map π := AddSubgroup.mem_map.mpr ⟨x, AddSubgroup.zmultiples_le.mp
        (show AddSubgroup.zmultiples x ≤ K from le_sup_right), rfl⟩
      have hg := increase hp hHK (π x) hKx (by rw [← map_nsmul, hx, map_zero] : p^i • π x = 0) hn
      have hK : Nat.card K ≤ Nat.card (K.map π)^d := by
        calc
          _ ≤ Nat.card H * Nat.card (AddSubgroup.zmultiples x) := card_join _ _
          _ ≤ Nat.card (H.map π)^d * p^d := by
            rw [Nat.card_zmultiples]
            exact Nat.mul_le_mul hsize ((addOrderOf_le_of_nsmul_eq_zero
              (pow_pos hp.pos _) hx).trans (Nat.pow_le_pow_right hp.pos (hd p i hp hm)))
          _ ≤ _ := by rw [← mul_pow]; exact Nat.pow_le_pow_left hg d
      have hmem' : K ∈ univ.filter P := mem_filter.mpr
        ⟨mem_univ _, hle.trans le_sup_left, ready_join hr hp h x hx, hK⟩
      exact hn ((AddSubgroup.eq_of_le_of_card_ge hHK (hmax _ hmem')) ▸ hKx)
    · obtain ⟨y,hy,ho,hπ⟩ := hl p i hp hm (Nat.le_of_lt_succ hlt) x hx
      exact ⟨y, hle hy, ho, hπ⟩

/-- One subgroup carries all prime-power lifts, at cost the maximum
prime valuation rather than the number of torsion layers. -/
theorem height_lifts (π : X →+ Y) (hd : Height m d) (hm : 0 < m) :
    ∃ H : AddSubgroup X, Nat.card H ≤ (Nat.card Y)^d ∧
      ∀ p i : ℕ, p.Prime → p^i ∣ m → ∀ x : X, p^i • x = 0 →
        ∃ y ∈ H, p^i • y = 0 ∧ π y = π x := by
  obtain ⟨H,-,hc,hl⟩ := by_order π hd m
  refine ⟨H,hc.trans (Nat.pow_le_pow_left
    (Nat.card_le_card_of_injective (fun x : H.map π => x.val) Subtype.val_injective) d),?_⟩
  exact fun p i hp hi => hl p i hp hi (Nat.le_of_dvd hm hi)


end
end FourAnalysis.Inversion
