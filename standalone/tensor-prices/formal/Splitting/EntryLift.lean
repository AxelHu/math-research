module
public import Splitting.BasisPair

/-!
# A single divisibility equation with prescribed residues and forced zeros
-/

@[expose] public section

namespace PhasePrices.Splitting
noncomputable section


namespace Lift
open Matrix Finset

variable {I J R k : Type*} [CommRing R] [CommRing k]

/-- The two residues prescribe the equation modulo the uniformizer. If at
least one entry has to vanish, the remaining one is uniquely determined. -/
theorem entry_lift (ρ : Reduction R k) (x y : k) (d : R) (u v : ℕ)
    (F G : Prop) (eq : ρ.π d = x - y)
    (hx : 0 < u → x = 0) (hy : 0 < v → y = 0)
    (hd : ρ.p ^ min u v ∣ d)
    (hF : F → 0 < u ∧ ρ.p ^ v ∣ d) (hG : G → 0 < v ∧ ρ.p ^ u ∣ d)
    (hFG : F → G → d = 0) :
    ∃ a b : R, ρ.π a = x ∧ ρ.π b = y ∧ ρ.p ^ u ∣ a ∧ ρ.p ^ v ∣ b ∧
      a - b = d ∧ (F → a = 0) ∧ (G → b = 0) := by
  by_cases hf : F
  · obtain ⟨hu,hdiv⟩ := hF hf
    rw [hx hu, zero_sub] at eq
    exact ⟨0, -d, by rw [hx hu, map_zero], by rw [map_neg, eq, neg_neg],
      dvd_zero _, dvd_neg.mpr hdiv, by rw [zero_sub, neg_neg], fun _ => rfl,
      fun hg => by rw [hFG hf hg, neg_zero]⟩
  by_cases hg : G
  · obtain ⟨hv,hdiv⟩ := hG hg
    rw [hy hv, sub_zero] at eq
    exact ⟨d, 0, eq, by rw [hy hv, map_zero], hdiv, dvd_zero _, sub_zero d,
      fun h => (hf h).elim, fun _ => rfl⟩
  by_cases hpos : 0 < u ∧ v ≤ u
  · rw [hx hpos.1, zero_sub] at eq
    rw [min_eq_right hpos.2] at hd
    exact ⟨0, -d, by rw [hx hpos.1, map_zero], by rw [map_neg, eq, neg_neg],
      dvd_zero _, dvd_neg.mpr hd, by rw [zero_sub, neg_neg],
      fun h => (hf h).elim, fun h => (hg h).elim⟩
  by_cases hv : 0 < v
  · rw [hy hv, sub_zero] at eq
    rw [min_eq_left (by omega)] at hd
    exact ⟨d, 0, eq, by rw [hy hv, map_zero], hd, dvd_zero _, sub_zero d,
      fun h => (hf h).elim, fun h => (hg h).elim⟩
  obtain ⟨b,hb⟩ := ρ.onto y
  have hu0 : u = 0 := by omega
  have hv0 : v = 0 := by omega
  exact ⟨d+b, b, by rw [map_add, eq, hb, sub_add_cancel], hb,
    by simp [hu0], by simp [hv0], add_sub_cancel_right d b,
    fun h => (hf h).elim, fun h => (hg h).elim⟩

/-- The residual case analysis after the two automatic divisibility bounds. -/
theorem exceptional_types {a b c d r : ℕ}
    (ha : a ≤ b) (hb : b ≤ 5) (hc : c ≤ d) (hd : d ≤ 5) (hr : 0 < r)
    (gap : max 1 (a-d-r) < min (a-c-r) (b-d-r)) :
    (r = 1 ∧ d + 1 < a) ∨
    (r = 1 ∧ a = 3 ∧ b = 5 ∧ c = 0 ∧ d = 2) ∨
    (r = 2 ∧ a = 4 ∧ b = 5 ∧ c = 0 ∧ d = 1) := by
  omega

end Lift

end
end PhasePrices.Splitting
