import SmallCharacteristic.Normalized

/-!
Two-pole elimination without changing the source coordinate. Here
n is a Frobenius power, and m is the multiplicity of either pole
of the inverse matrix. In the cubic case n=s² and m=s-1.
-/

open Polynomial Matrix

namespace SmallCharacteristic.Inverse

variable {K : Type*} [Field K] {m n p a : ℕ}

theorem two_root_factorization [DecidableEq K] {D : K[X]} (hn : D ≠ 0) (hs : D.Splits)
    (hc : D.roots.toFinset.card = 2)
    (hm : ∀ x ∈ D.roots.toFinset, rootMultiplicity x D = m) :
    ∃ u v d : K, u ≠ v ∧ d ≠ 0 ∧
      D = C d * ((X - C u) ^ m * (X - C v) ^ m) := by
  obtain ⟨u, v, huv, he⟩ := Finset.card_eq_two.mp hc
  refine ⟨u, v, D.leadingCoeff, huv, leadingCoeff_ne_zero.mpr hn, ?_⟩
  have hu := hm u (by rw [he]; simp)
  have hv := hm v (by rw [he]; simp)
  refine hs.eq_prod_roots.trans ?_
  rw [Finset.prod_multiset_map_count, he, Finset.prod_insert (by simp [huv]),
    Finset.prod_singleton, count_roots, count_roots, hu, hv]

theorem small_quotient {G H : K[X]} (hg : G ≠ 0)
    (hd : G ∣ H) (hdeg : H.natDegree ≤ G.natDegree) :
    ∃ c : K, H = C c * G := by
  obtain ⟨Q, rfl⟩ := hd
  by_cases hq : Q = 0
  · exact ⟨0, by simp [hq]⟩
  rw [natDegree_mul hg hq] at hdeg
  have he := eq_C_of_natDegree_eq_zero (p := Q) (by omega)
  exact ⟨Q.coeff 0, by rw [← he, mul_comm]⟩

theorem evaluate_pole [ExpChar K p] (hn : n = p ^ a)
    {U V : K[X]} (hu : U.natDegree ≤ m) (hv : V.natDegree ≤ m)
    (hmn : m ≤ n) (x : K) (hd : (X - C x) ^ m ∣ U + X ^ n * V) :
    ∃ c : K, U + C (x ^ n) * V = C c * (X - C x) ^ m := by
  have hd' : (X - C x) ^ m ∣ (X ^ n - C (x ^ n)) * V := by
    have e : (X - C x) ^ n = X ^ n - C (x ^ n) := by
      rw [hn, sub_pow_expChar_pow, C_pow]
    rw [← e]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ hmn) _
  apply small_quotient (pow_ne_zero _ (X_sub_C_ne_zero _))
  · convert dvd_sub hd hd' using 1
    ring
  · rw [natDegree_pow, natDegree_X_sub_C, mul_one]
    exact (natDegree_add_le _ _).trans (max_le hu
      (natDegree_mul_le.trans (by rw [natDegree_C, zero_add]; exact hv)))

theorem two_pole_elimination [ExpChar K p] (hn : n = p ^ a)
    {U V D F : K[X]} {u v d : K}
    (hu : U.natDegree ≤ m) (hv : V.natDegree ≤ m) (hmn : m ≤ n)
    (huv : u ≠ v) (hd : d ≠ 0)
    (hfac : D = C d * ((X - C u) ^ m * (X - C v) ^ m))
    (he : D * F = U + X ^ n * V) :
    ∃ b c : K, F = C b * (X - C u) ^ (n - m) + C c * (X - C v) ^ (n - m) := by
  obtain ⟨b, hb⟩ := evaluate_pole hn hu hv hmn u (by
    rw [← he, hfac]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) _)
  obtain ⟨c, hc⟩ := evaluate_pole hn hu hv hmn v (by
    rw [← he, hfac]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_left _ _) _) _)
  let scale := d * (v ^ n - u ^ n)
  have hscale : scale ≠ 0 := by
    refine mul_ne_zero hd (sub_ne_zero.mpr ?_)
    intro h
    rw [hn] at h
    exact huv.symm (iterateFrobenius_inj K p a h)
  have powdiff (x : K) :
      (X - C x) ^ m * (X - C x) ^ (n - m) = X ^ n - C (x ^ n) := by
    rw [← pow_add, Nat.add_sub_of_le hmn, hn, sub_pow_expChar_pow, C_pow]
  have hs : C scale * F =
      C c * (X - C u) ^ (n - m) - C b * (X - C v) ^ (n - m) := by
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero m (X_sub_C_ne_zero u))
      (pow_ne_zero m (X_sub_C_ne_zero v)))
    unfold scale
    rw [map_mul, map_sub]
    rw [hfac] at he
    linear_combination
      (C (v ^ n) - C (u ^ n)) * he +
      (X ^ n - C (u ^ n)) * hc -
      (X ^ n - C (v ^ n)) * hb -
      C c * (X - C v) ^ m * powdiff u +
      C b * (X - C u) ^ m * powdiff v
  refine ⟨scale⁻¹ * c, -(scale⁻¹ * b), ?_⟩
  have hi : C scale⁻¹ * C scale = 1 := by
    rw [← map_mul, inv_mul_cancel₀ hscale, map_one]
  rw [map_mul, map_neg, map_mul]
  linear_combination C scale⁻¹ * hs - F * hi

end SmallCharacteristic.Inverse
