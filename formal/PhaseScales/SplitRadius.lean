import PhaseScales.SplitNorm

/-!
# The least split prime with negative character

A minimizing norm witness is primitive. A prime divisor with negative
character must therefore split, and is at most twice the squared radius.
Conversely a short representation of a split prime gives a small witness.
-/

namespace PhaseScales

variable {p q : ℕ} [Fact p.Prime]

theorem allowed_large (hp : p % 8 = 1) : 5 < p := by
  have := (Fact.out : Nat.Prime p).one_lt
  omega

theorem allowed_root (hp : p % 8 = 1) : ∃ t : ZMod p, t ^ 2 = 2 := by
  obtain ⟨r,hr⟩ := (isSquare_iff_exists_sq _).mp
    ((ZMod.exists_sq_eq_two_iff (p := p) (by omega)).mpr (Or.inl hp))
  exact ⟨r,hr.symm⟩

theorem char_natAbs (hp : p % 8 = 1) (x : ℤ) :
    quadraticChar (ZMod p) x.natAbs = quadraticChar (ZMod p) x := by
  have hm : quadraticChar (ZMod p) (-1) = 1 := by
    rw [quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero),
      FiniteField.isSquare_neg_one_iff, ZMod.card]
    omega
  rcases (Int.natAbs_eq_iff (a := x) (n := x.natAbs)).mp rfl with h | h
  · exact congrArg (quadraticChar (ZMod p)) (by simpa using congrArg (Int.cast (R := ZMod p)) h.symm)
  · have he : (x : ZMod p) = -1 * (x.natAbs : ZMod p) := by
      simpa using congrArg (Int.cast (R := ZMod p)) h
    rw [he, map_mul, hm, one_mul]

theorem negative_prime_factor {n : ℕ} (h : quadraticChar (ZMod p) n = -1) :
    ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ quadraticChar (ZMod p) q = -1 := by
  induction n using Nat.recOnMul with
  | zero => simp at h
  | one => simp at h
  | prime q hq => exact ⟨q,hq,dvd_rfl,h⟩
  | mul a b ha hb =>
    by_cases h₁ : quadraticChar (ZMod p) a = -1
    · obtain ⟨q,hq,hd,he⟩ := ha h₁
      exact ⟨q,hq,dvd_mul_of_dvd_left hd _,he⟩
    have h₂ : quadraticChar (ZMod p) b = -1 := by
      rw [Nat.cast_mul, quadraticChar_neg_one_iff_not_isSquare] at h
      rw [quadraticChar_neg_one_iff_not_isSquare] at h₁ ⊢
      exact fun hb' => h ((not_not.mp h₁).mul hb')
    obtain ⟨q,hq,hd,he⟩ := hb h₂
    exact ⟨q,hq,dvd_mul_of_dvd_right hd _,he⟩

private theorem primitive {a b : ℤ} (hp : p % 8 = 1)
    (hs : max a.natAbs b.natAbs = normRadius p)
    (hn : quadraticChar (ZMod p) (↑(a ^ 2 - 2 * b ^ 2 : ℤ)) = -1)
    (hq : q.Prime) (ha : (q : ℤ) ∣ a) (hb : (q : ℤ) ∣ b) : False := by
  obtain ⟨t,ht⟩ := allowed_root hp
  have h₁ := normRadius_pos ht (by omega)
  obtain ⟨x,rfl⟩ := ha
  obtain ⟨y,rfl⟩ := hb
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast] at hs
  have h₂ : max x.natAbs y.natAbs < normRadius p := by
    have hx : 2 * x.natAbs ≤ q * x.natAbs := Nat.mul_le_mul_right _ hq.two_le
    have hy : 2 * y.natAbs ≤ q * y.natAbs := Nat.mul_le_mul_right _ hq.two_le
    omega
  have hB := (normBox_iff_lt_radius ht (by omega)).mpr h₂
  have hw := hB x y (le_max_left _ _) (le_max_right _ _)
  rw [ne_eq] at hw
  rw [quadraticChar_neg_one_iff_not_isSquare] at hn hw
  apply hn
  rw [show (↑q * x : ℤ) ^ 2 - 2 * (↑q * y) ^ 2 =
    (↑q : ℤ)^2 * (x ^ 2 - 2 * y ^ 2) by ring, Int.cast_mul, Int.cast_pow]
  exact ((isSquare_iff_exists_sq _).mpr ⟨_,rfl⟩).mul (not_not.mp hw)

def NegativeSplit (p : ℕ) [Fact p.Prime] (q : ℕ) : Prop :=
  Split q ∧ quadraticChar (ZMod p) q = -1

noncomputable def splitPrime (p : ℕ) [Fact p.Prime] : ℕ :=
  sInf {q | NegativeSplit p q}

theorem negative_split_exists (hp : p % 8 = 1) :
    ∃ q ≤ 2 * normRadius p ^ 2, NegativeSplit p q := by
  obtain ⟨t,ht⟩ := allowed_root hp
  obtain ⟨a,b,hs,hn⟩ := normRadius_witness ht (by omega)
  have hn' := (char_natAbs hp (a ^ 2 - 2 * b ^ 2)).trans hn
  obtain ⟨q,hq,hd,hc⟩ := negative_prime_factor hn'
  have hpos : 0 < (a ^ 2 - 2 * b ^ 2).natAbs := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h] at hn'
    simp at hn'
  have hlow := Nat.le_of_dvd hpos hd
  refine ⟨q,hlow.trans (norm_bound (by omega) (by omega)),⟨hq,?_⟩,hc⟩
  have h₂ : q ≠ 2 := by
    rintro rfl
    rw [Nat.cast_ofNat, ← ht, quadraticChar_neg_one_iff_not_isSquare] at hc
    exact hc ((isSquare_iff_exists_sq _).mpr ⟨t,rfl⟩)
  letI : Fact q.Prime := ⟨hq⟩
  apply (ZMod.exists_sq_eq_two_iff h₂).mp
  have hz : (↑(a ^ 2 - 2 * b ^ 2 : ℤ) : ZMod q) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, ← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
    exact hd
  push_cast at hz
  have he := sub_eq_zero.mp hz
  have hb : (b : ZMod q) ≠ 0 := by
    intro hb
    have ha : (a : ZMod q) = 0 := by
      rw [hb, zero_pow (by decide), mul_zero] at he
      exact sq_eq_zero_iff.mp he
    exact primitive hp hs hn hq ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ha)
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hb)
  exact (isSquare_iff_exists_sq _).mpr
    ⟨(a : ZMod q) / b, by rw [div_pow, he, mul_div_cancel_right₀ _ (pow_ne_zero _ hb)]⟩

theorem splitPrime_spec (hp : p % 8 = 1) : NegativeSplit p (splitPrime p) := by
  obtain ⟨q,_,hq⟩ := negative_split_exists hp
  exact Nat.sInf_mem (s := {q | NegativeSplit p q}) ⟨q,hq⟩

theorem radius_le_sqrt_split (hp : p % 8 = 1) (hq : NegativeSplit p q) :
    normRadius p ≤ q.sqrt := by
  obtain ⟨t,ht⟩ := allowed_root hp
  obtain ⟨a,b,ha,hb,he⟩ := split_representation hq.1
  apply le_of_not_gt
  intro hs
  apply (normBox_iff_lt_radius ht (by omega)).mpr hs a b ha hb
  rw [← char_natAbs hp, he]
  exact hq.2

theorem splitPrime_bounds (hp : p % 8 = 1) :
    normRadius p ^ 2 ≤ splitPrime p ∧ splitPrime p ≤ 2 * normRadius p ^ 2 := by
  obtain ⟨q,hq,he⟩ := negative_split_exists hp
  rw [pow_two]
  exact ⟨Nat.le_sqrt.mp (radius_le_sqrt_split hp (splitPrime_spec hp)),
    (Nat.sInf_le (s := {q | NegativeSplit p q}) (m := q) he).trans (by rwa [← pow_two])⟩

end PhaseScales
