import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The arithmetic of the three ramified fibers in Proposition 5.1. -/

namespace SmallCharacteristic.Signatures

variable {p h a b c : ℕ}

/-- The inequality and the modular sum select four possible signatures. -/
def Allowed (p a b c : ℕ) : Prop :=
  (a = 2 ∧ b = 2 ∧ 2 * c = p + 1) ∨
  (a = 2 ∧ b = 3 ∧ c = 3 ∧ p = 11) ∨
  (a = 2 ∧ b = 3 ∧ c = 4 ∧ p = 23) ∨
  (a = 2 ∧ b = 3 ∧ c = 5 ∧ p = 59)

theorem spherical {u v w : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (hu : a * u ≤ h) (hv : b * v ≤ h) (hw : c * w ≤ h)
    (hrh : h + 2 ≤ u + v + w) :
    a * b * c < a * b + a * c + b * c := by
  have hsum : (h + 2) * (a * b * c) ≤ h * (a * b + a * c + b * c) := by
    linarith only [Nat.mul_le_mul_right (a * b * c) hrh,
      Nat.mul_le_mul_right (b * c) hu, Nat.mul_le_mul_right (a * c) hv,
      Nat.mul_le_mul_right (a * b) hw]
  by_contra! he
  have hpos := Nat.mul_pos (Nat.mul_pos (show 0 < a by omega) (show 0 < b by omega))
    (show 0 < c by omega)
  linarith only [hsum, hpos, Nat.mul_le_mul_left h he]

theorem reciprocal_congruence {i j k : ℕ}
    (hi : a * (i + 1) ≡ 1 [MOD p]) (hj : b * (j + 1) ≡ 1 [MOD p])
    (hk : c * (k + 1) ≡ 1 [MOD p]) (hs : p ∣ i + j + k) :
    a * b + a * c + b * c ≡ 3 * a * b * c [MOD p] := by
  have hsum := ((hk.mul_right (a * b)).add (hj.mul_right (a * c))).add
    (hi.mul_right (b * c))
  calc
    _ = 1 * (a * b) + 1 * (a * c) + 1 * (b * c) := by ring
    _ ≡ _ [MOD p] := hsum.symm
    _ = (i + j + k + 3) * (a * b * c) := by ring
    _ ≡ (0 + 3) * (a * b * c) [MOD p] :=
      ((Nat.modEq_zero_iff_dvd.mpr hs).add (Nat.ModEq.refl 3)).mul_right _
    _ = _ := by ring

theorem classify (hp : p.Prime) (ha : 2 ≤ a) (hab : a ≤ b)
    (hbc : b ≤ c) (hcp : c < p)
    (hs : a * b * c < a * b + a * c + b * c)
    (hr : a * b + a * c + b * c ≡ 3 * a * b * c [MOD p]) :
    Allowed p a b c := by
  have a2 : a = 2 := by
    by_contra! ne
    linarith only [hs, Nat.mul_le_mul_left (a * b) (show 3 ≤ c by omega),
      Nat.mul_le_mul_left (a * c) (show 3 ≤ b by omega),
      Nat.mul_le_mul_left (b * c) (show 3 ≤ a by omega)]
  subst a
  have b23 : b = 2 ∨ b = 3 := by
    by_contra! ne
    linarith only [hs, Nat.mul_le_mul_left b (show 4 ≤ c by omega),
      Nat.mul_le_mul_left c (show 4 ≤ b by omega)]
  rcases b23 with rfl | rfl
  · have hd : p ∣ 4 * (2 * c - 1) := by
      have h := (Nat.modEq_iff_dvd' (by omega)).mp hr
      convert h using 1
      omega
    have hh : p ∣ 2 * c - 1 := by
      rcases hp.dvd_mul.mp hd with h | h
      · have h2 := hp.dvd_of_dvd_pow (n := 2) (m := 2) h
        have := Nat.le_of_dvd (by decide) h2
        omega
      · exact h
    have he := Nat.eq_of_dvd_of_lt_two_mul (by omega) hh (by omega)
    exact Or.inl ⟨rfl, rfl, by omega⟩
  · have hc : c = 3 ∨ c = 4 ∨ c = 5 := by omega
    rcases hc with rfl | rfl | rfl
    · have hd : p ∣ 3 * 11 := (Nat.modEq_iff_dvd' (by decide)).mp hr
      have h11 := (hp.dvd_mul.mp hd).resolve_left
        (fun h => by have := Nat.le_of_dvd (by decide) h; omega)
      have he := (Nat.dvd_prime (show Nat.Prime 11 by decide)).mp h11
      exact Or.inr (Or.inl ⟨rfl, rfl, rfl, by omega⟩)
    · have hd : p ∣ 2 * 23 := (Nat.modEq_iff_dvd' (by decide)).mp hr
      have h23 := (hp.dvd_mul.mp hd).resolve_left
        (fun h => by have := Nat.le_of_dvd (by decide) h; omega)
      have he := (Nat.dvd_prime (show Nat.Prime 23 by decide)).mp h23
      exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by omega⟩))
    · have hd : p ∣ 59 := (Nat.modEq_iff_dvd' (by decide)).mp hr
      have he := (Nat.dvd_prime (show Nat.Prime 59 by decide)).mp hd
      exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, by omega⟩))

theorem degree_divisors (hs : Allowed p a b c) :
    a ∣ p + 1 ∧ b ∣ p + 1 ∧ c ∣ p + 1 := by
  rcases hs with ⟨rfl, rfl, he⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · rw [← he]
    exact ⟨dvd_mul_right _ _, dvd_mul_right _ _, dvd_mul_left _ _⟩
  all_goals decide

theorem multiplicity {m : ℕ} (hp : p.Prime) (ha : 2 ≤ a) (hap : a < p)
    (hm : m < p) (hd : a ∣ p + 1) (hr : a * (m + 1) ≡ 1 [MOD p]) :
    m = (p + 1) / a - 1 := by
  have hc := hp.coprime_iff_not_dvd.mpr (fun h : p ∣ a => by
    have := Nat.le_of_dvd (by omega) h
    omega)
  have hs : p + 1 ≡ 1 [MOD p] := by
    simpa only [zero_add] using
      (Nat.modEq_zero_iff_dvd.mpr (dvd_refl p)).add (Nat.ModEq.refl 1)
  have hdv : 0 < (p + 1) / a := Nat.div_pos (by omega) (by omega)
  have hmod : m + 1 ≡ (p + 1) / a - 1 + 1 [MOD p] := by
    apply Nat.ModEq.cancel_left_of_coprime hc
    rw [Nat.sub_add_cancel hdv, Nat.mul_div_cancel' hd]
    exact hr.trans hs.symm
  have hlt : (p + 1) / a < p := by
    apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
    linarith only [Nat.mul_le_mul_left p ha, hap, ha]
  exact (Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) hmod).eq_of_lt_of_lt hm (by omega)

/-- The arithmetic inputs of Proposition 5.1 are the three tame-index
bounds, the Riemann--Hurwitz count, and the multiplicity congruences. -/
theorem from_fibers {i j k u v w : ℕ}
    (hp : p.Prime) (ha : 2 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcp : c < p)
    (hu : a * u ≤ h) (hv : b * v ≤ h) (hw : c * w ≤ h)
    (hrh : h + 2 ≤ u + v + w)
    (hi : a * (i + 1) ≡ 1 [MOD p]) (hj : b * (j + 1) ≡ 1 [MOD p])
    (hk : c * (k + 1) ≡ 1 [MOD p]) (hs : p ∣ i + j + k)
    (hip : i < p) (hjp : j < p) (hkp : k < p) :
    Allowed p a b c ∧ i = (p + 1) / a - 1 ∧ j = (p + 1) / b - 1 ∧
      k = (p + 1) / c - 1 := by
  have hsig := classify hp ha hab hbc hcp
    (spherical ha (by omega) (by omega) hu hv hw hrh)
    (reciprocal_congruence hi hj hk hs)
  obtain ⟨da, db, dc⟩ := degree_divisors hsig
  exact ⟨hsig, multiplicity hp ha (by omega) hip da hi,
    multiplicity hp (by omega) (by omega) hjp db hj,
    multiplicity hp (by omega) hcp hkp dc hk⟩

end SmallCharacteristic.Signatures
