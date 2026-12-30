module
public import Mathlib.GroupTheory.PGroup

/-!
# Coprime fixed points in an invariant orbit
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace PointedBlocks

open Finset
open scoped Classical

namespace Orbit

open MulAction

variable {G X : Type*} [Group G] [Finite G] [MulAction G X]

/-- A cyclic operator of prime order on a stable finite subset of coprime size. -/
theorem prime_exists {S : Set X} {u : Equiv.Perm X} {q : ℕ} (hq : q.Prime)
    (hs : ∀ x, u x ∈ S ↔ x ∈ S) (hu : ∀ x ∈ S, (u ^ q) x = x)
    [Finite S] (hc : ¬ q ∣ Nat.card S) :
    ∃ x ∈ S, u x = x := by
  have : Fact q.Prime := ⟨hq⟩
  let := Fintype.ofFinite S
  rw [Nat.card_eq_fintype_card] at hc
  have h : (u.subtypePerm hs) ^ q ^ 1 = 1 := by
    rw [pow_one, Equiv.Perm.subtypePerm_pow]
    ext a
    exact hu a.val a.property
  obtain ⟨x, hx⟩ := Equiv.Perm.exists_fixed_point_of_prime hc h
  exact ⟨x.val, x.property, congrArg Subtype.val hx⟩

theorem orbit_card [Finite X] (x : X) : Nat.card (orbit G x) ∣ Nat.card G := by
  let := Fintype.ofFinite G
  let := Fintype.ofFinite (orbit G x)
  let := Fintype.ofFinite (stabilizer G x)
  simp only [Nat.card_eq_fintype_card]
  exact ⟨_, (card_orbit_mul_card_stabilizer_eq_card_group G x).symm⟩

omit [Finite G] in
theorem transporter_card (x y : X) (hy : y ∈ orbit G x) :
    Nat.card {g : G | g • x = y} ∣ Nat.card G := by
  obtain ⟨a, rfl⟩ := mem_orbit_iff.mp hy
  let e : stabilizer G x ≃ {g : G | g • x = a • x} :=
    { toFun := fun h => ⟨a * h.val, by rw [Set.mem_ofPred_eq, mul_smul, mem_stabilizer_iff.mp h.property]⟩
      invFun := fun g => ⟨a⁻¹ * g.val, mem_stabilizer_iff.mpr (by
        rw [mul_smul, g.property, inv_smul_smul])⟩
      left_inv := fun h => Subtype.ext (inv_mul_cancel_left a h.val)
      right_inv := fun g => Subtype.ext (mul_inv_cancel_left a g.val) }
  rw [← Nat.card_congr e]
  exact (stabilizer G x).card_subgroup_dvd_card

omit [Finite G] in
theorem compatible_pow (u : Equiv.Perm X) (a : MulAut G)
    (h : ∀ (g : G) x, u (g • x) = a g • u x) (n : ℕ) (g : G) (x : X) :
    (u ^ n) (g • x) = (a ^ n) g • (u ^ n) x := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [pow_succ', Equiv.Perm.mul_apply, MulAut.mul_apply, ih, h]

theorem stable_pow (u : Equiv.Perm X) {S : Set X} (hs : ∀ x, u x ∈ S ↔ x ∈ S)
    (n : ℕ) (x : X) : (u ^ n) x ∈ S ↔ x ∈ S := by
  induction n with
  | zero => simp
  | succ n ih => simpa only [pow_succ', Equiv.Perm.mul_apply, hs] using ih

omit [Finite G] in
theorem sub_transporter_card (H : Subgroup G) (x y : X) (hy : y ∈ orbit H x) :
    Nat.card {g : G | g ∈ H ∧ g • x = y} ∣ Nat.card G := by
  let e : {g : H | g • x = y} ≃ {g : G | g ∈ H ∧ g • x = y} :=
    { toFun := fun h => ⟨h.val.val, h.val.property, h.property⟩
      invFun := fun g => ⟨⟨g.val, g.property.1⟩, g.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Nat.card_congr e]
  exact (transporter_card x y hy).trans H.card_subgroup_dvd_card

theorem fixed_orbit [Finite X] {n : ℕ} (hn : 0 < n)
    (hc : n.Coprime (Nat.card G)) (u : Equiv.Perm X) (a : MulAut G)
    (hu : u ^ n = 1) (ha : a ^ n = 1)
    (h : ∀ (g : G) x, u (g • x) = a g • u x) (z : X)
    (hs : ∀ x, u x ∈ orbit G z ↔ x ∈ orbit G z) :
    (∃ x ∈ orbit G z, u x = x) ∧
      (∀ x ∈ orbit G z, ∀ y ∈ orbit G z, u x = x → u y = y →
        ∃ g : G, a g = g ∧ g • x = y) := by
  induction n using Nat.strong_induction_on generalizing u a with
  | ind n ih =>
    by_cases hn1 : n = 1
    · rw [hn1, pow_one] at hu ha
      subst u a
      refine ⟨⟨z, mem_orbit_self z, rfl⟩, ?_⟩
      intro x hx y hy _ _
      obtain ⟨s, rfl⟩ := mem_orbit_iff.mp hx
      obtain ⟨t, rfl⟩ := mem_orbit_iff.mp hy
      exact ⟨t * s⁻¹, rfl, by rw [mul_smul, inv_smul_smul]⟩
    obtain ⟨q, hq, m, hm⟩ := Nat.exists_prime_and_dvd hn1
    have hm0 : 0 < m := Nat.pos_of_ne_zero (by intro he; simp [he] at hm; omega)
    have hm1 : m < n := hm.symm ▸ (by
      simpa using Nat.mul_lt_mul_of_pos_right hq.one_lt hm0 : m < q * m)
    have hm2 : m.Coprime (Nat.card G) := hc.of_dvd_left ⟨q, hm.trans (Nat.mul_comm q m)⟩
    have hqg : q.Coprime (Nat.card G) := hc.of_dvd_left ⟨m, hm⟩
    obtain ⟨⟨w, hw, hw'⟩, htr⟩ := ih m hm1 hm0 hm2 (u ^ q) (a ^ q)
      (by rw [← pow_mul, ← hm, hu]) (by rw [← pow_mul, ← hm, ha])
      (compatible_pow u a h q) (stable_pow u hs q)
    let H : Subgroup G := (a ^ q).toMonoidHom.eqLocus (MonoidHom.id G)
    have memH (g : G) : g ∈ H ↔ (a ^ q) g = g := Iff.rfl
    have memO (x : X) : x ∈ orbit H w ↔ x ∈ orbit G z ∧ (u ^ q) x = x := by
      constructor
      · rintro ⟨g, rfl⟩
        change g.val • w ∈ orbit G z ∧ (u ^ q) (g.val • w) = g.val • w
        refine ⟨?_, ?_⟩
        · obtain ⟨s, hs'⟩ := mem_orbit_iff.mp hw
          exact mem_orbit_iff.mpr ⟨g.val * s, by rw [mul_smul, hs']⟩
        · rw [compatible_pow u a h, (memH g.val).mp g.property, hw']
      · rintro ⟨hx, hfix⟩
        obtain ⟨g, hg, hg'⟩ := htr w hw x hx hw' hfix
        exact ⟨⟨g, hg⟩, hg'⟩
    constructor
    · have st (x : X) : u x ∈ orbit H w ↔ x ∈ orbit H w := by
        rw [memO, memO, hs, ← Equiv.Perm.mul_apply, (Commute.self_pow u q).eq.symm,
          Equiv.Perm.mul_apply, u.injective.eq_iff]
      obtain ⟨x, hx, hfix⟩ := prime_exists hq st (fun y hy => ((memO y).mp hy).2)
        (hq.coprime_iff_not_dvd.mp
          (hqg.of_dvd_right ((orbit_card w (G := H)).trans H.card_subgroup_dvd_card)))
      exact ⟨x, ((memO x).mp hx).1, hfix⟩
    · intro x hx y hy hx' hy'
      have point (v : X) (hv : u v = v) : (u ^ q) v = v := by
        suffices hpow : ∀ i : ℕ, (u ^ i) v = v from hpow q
        intro i
        induction i with
        | zero => simp
        | succ i hi => simp [pow_succ', hi, hv]
      obtain ⟨b, hb, hb'⟩ := htr x hx y hy (point x hx') (point y hy')
      have z' : y ∈ orbit H x := ⟨⟨b, hb⟩, hb'⟩
      let S := {g : G | g ∈ H ∧ g • x = y}
      have st (g : G) : MulAut.toPerm G a g ∈ S ↔ g ∈ S := by
        change (a g ∈ H ∧ a g • x = y) ↔ g ∈ H ∧ g • x = y
        rw [memH, memH, ← MulAut.mul_apply, (Commute.self_pow a q).eq.symm,
          MulAut.mul_apply, a.injective.eq_iff]
        have ht : u (g • x) = a g • x := by rw [h, hx']
        exact and_congr_right' (by rw [← ht, ← u.injective.eq_iff (a := g • x)
          (b := y), hy'])
      obtain ⟨g, hg, hfix⟩ := prime_exists hq st (by
        intro g hg
        rw [← map_pow]
        exact (memH g).mp hg.1)
        (hq.coprime_iff_not_dvd.mp (hqg.of_dvd_right (sub_transporter_card H x y z')))
      exact ⟨g, hfix, hg.2⟩

end Orbit

end PointedBlocks

end
end CommutingLifts
