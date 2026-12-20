import WeightedSpectrum.AffineDigits

/-! A digit that can also be inserted earlier has a short prefix
description. We discard all such prefixes and retain odd ones. -/

namespace WeightedSpectrum.Four
open Finset

/-- A prefix compatible with an insertion at an earlier place j.
The free second coordinate is strictly smaller than the dyadic
length divided by q. -/
def forbidden (r q i j : ℕ) : Finset ℕ :=
  (range (2^j) ×ˢ range (2^(i-j) / q)).image fun z =>
    2^(i-j) * z.1 + r * (z.2 + 1)

def bad (r q i : ℕ) := (range i).biUnion (forbidden r q i)

def candidates (i : ℕ) : Finset ℕ :=
  (range (2^(i-1))).image fun u => 2*u+1

def safe (r q i : ℕ) : Finset ℕ := candidates i \ bad r q i

theorem forbidden_card {i j : ℕ} (r q : ℕ) (hj : j < i) :
    (forbidden r q i j).card * q ≤ 2^i := by
  unfold forbidden
  refine (Nat.mul_le_mul_right _ card_image_le).trans ?_
  rw [card_product, card_range, card_range, mul_assoc]
  refine (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)).trans_eq ?_
  rw [← pow_add, Nat.add_sub_of_le hj.le]

theorem bad_card (r q i : ℕ) :
    (bad r q i).card * q ≤ i * 2^i := by
  unfold bad
  refine (Nat.mul_le_mul_right _ card_biUnion_le).trans ?_
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ _j ∈ range i, 2^i :=
      sum_le_sum fun j hj => forbidden_card r q (mem_range.mp hj)
    _ = i * 2^i := by rw [sum_const, card_range, smul_eq_mul]

theorem candidates_card {i : ℕ} (hi : 0 < i) : (candidates i).card * 2 = 2^i := by
  unfold candidates
  rw [card_image_iff.mpr (fun x _ y _ h => by omega), card_range,
    ← pow_succ, Nat.sub_add_cancel hi]

theorem safe_card {r q i : ℕ} (hi : 0 < i) (h : 4*i ≤ q) :
    2^i ≤ 4 * (safe r q i).card := by
  have hb : 4 * (bad r q i).card ≤ 2^i := by
    apply Nat.le_of_mul_le_mul_right _ hi
    calc
      _ = (bad r q i).card * (4*i) := by ring
      _ ≤ (bad r q i).card * q := Nat.mul_le_mul_left _ h
      _ ≤ i * 2^i := bad_card r q i
      _ = 2^i * i := mul_comm _ _
  have hc := candidates_card hi
  unfold safe
  have hs : (candidates i).card ≤
      (candidates i \ bad r q i).card + (bad r q i).card :=
    card_le_card_sdiff_add_card
  omega

theorem safe_lt {r q i u : ℕ} (hi : 0 < i) (hu : u ∈ safe r q i) :
    u < 2^i ∧ u % 2 = 1 := by
  obtain ⟨v, hv, rfl⟩ := mem_image.mp (mem_sdiff.mp hu).1
  have hv' := mem_range.mp hv
  have he : 2^(i-1) * 2 = (2:ℕ)^i := by rw [← pow_succ, Nat.sub_add_cancel hi]
  omega


private theorem decode_collision {r q n d u v x y : ℕ}
    (hr : 0 < r) (hq : r ≤ q) (hn : 0 < n) (hc : r.Coprime (q*n))
    (hu : u % 2 = 1) (hx : x % 2 = 0)
    (hv : v < n) (hy : y < n*d)
    (h : q*n*u + r*v = q*n*x + r*y) :
    ∃ t < d / q, u = x + r*(t+1) := by
  have hp : 0 < q := hr.trans_le hq
  have hl : r*v < q*n := (Nat.mul_lt_mul_of_pos_left hv hr).trans_le
    (Nat.mul_le_mul_right n hq)
  have hux : x < u := by
    by_contra! h'
    have hlt : u+1 ≤ x := by omega
    have hm := Nat.mul_le_mul_left (q*n) hlt
    rw [Nat.mul_add, mul_one] at hm
    omega
  have he : q*n*(u-x) = r*y - r*v := by
    rw [Nat.mul_sub]
    omega
  have hdvd : r ∣ q*n*(u-x) := by
    rw [he]
    exact Nat.dvd_sub (dvd_mul_right _ _) (dvd_mul_right _ _)
  obtain ⟨w, hw⟩ := hc.dvd_of_dvd_mul_left hdvd
  have hw0 : 0 < w := by
    by_contra! h'
    have : w = 0 := by omega
    rw [this, mul_zero] at hw
    omega
  have hwq : w ≤ d/q := by
    rw [Nat.le_div_iff_mul_le hp]
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hr hn)
    calc
      _ = q*n*(r*w) := by ring
      _ ≤ r*y := by rw [← hw, he]; exact Nat.sub_le _ _
      _ ≤ r*n*d := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hy.le
  exact ⟨w-1, by omega, by rw [Nat.sub_add_cancel hw0, ← hw]; omega⟩

def digit (r q m i : ℕ) (z : ℕ × ℕ) : ℕ :=
  q * 2^(m-i) * z.1 + r*z.2

def fibre (r q m i : ℕ) : Finset ℕ :=
  (safe r q i ×ˢ range (2^(m-i))).image (digit r q m i)

variable {r q m i j : ℕ}

theorem fibre_disjoint (hr : 0 < r) (hq : r ≤ q)
    (hc : r.Coprime q) (ho : r.Coprime 2)
    (hji : j < i) (hi : i ≤ m) (hj : 0 < j) :
    Disjoint (fibre r q m i) (fibre r q m j) := by
  apply disjoint_left.mpr
  intro z hz hz'
  obtain ⟨⟨u,v⟩, huv, rfl⟩ := mem_image.mp hz
  obtain ⟨⟨x,y⟩, hxy, he⟩ := mem_image.mp hz'
  obtain ⟨hu, hv⟩ := mem_product.mp huv
  obtain ⟨hx, hy⟩ := mem_product.mp hxy
  have hu1 := (safe_lt (show 0 < i by omega) hu).2
  have hx1 := (safe_lt hj hx).1
  have hpow : (2:ℕ)^(m-j) = 2^(m-i) * 2^(i-j) := by
    rw [← pow_add]
    congr 1
    omega
  have hxx : 2^(i-j) * x % 2 = 0 := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (show i-j ≠ 0 by omega)
    rw [hd, pow_succ', mul_assoc]
    omega
  have hy' := mem_range.mp hy
  rw [hpow] at hy'
  have he' : q*2^(m-i)*u + r*v =
      q*2^(m-i)*(2^(i-j)*x) + r*y := by
    simpa only [digit, hpow, mul_assoc] using he.symm
  obtain ⟨t, ht, hu'⟩ := decode_collision hr hq (by positivity)
    (hc.mul_right (ho.pow_right _)) hu1 hxx (mem_range.mp hv) hy' he'
  apply (mem_sdiff.mp hu).2
  refine mem_biUnion.mpr ⟨j, mem_range.mpr hji, ?_⟩
  exact mem_image.mpr ⟨(x,t), mem_product.mpr ⟨mem_range.mpr hx1, mem_range.mpr ht⟩, hu'.symm⟩

end WeightedSpectrum.Four
