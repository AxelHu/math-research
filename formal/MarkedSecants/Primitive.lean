import MarkedSecants.Coefficients

/-! Removing the common divisor of the two class coefficients gives the
exact integral index that the intersection number must be a multiple of. -/
namespace MarkedSecants

variable {G a δ v : ℕ}

theorem gcd_complement (h : 2*a ≤ G) :
    G.gcd (G-2*a) = G.gcd (2*a) := by
  rw [← Nat.gcd_sub_self_left (Nat.sub_le G (2*a)), Nat.sub_sub_self h,
    Nat.gcd_sub_self_right h, Nat.gcd_comm]

theorem scaled_gcd (ha : 0 < a) (h : 2*a ≤ G) :
    G * (G.choose a).gcd (alpha G a) = G.gcd (2*a) * G.choose a := by
  rw [← Nat.gcd_mul_left, scaled_class (by omega) ha, Nat.gcd_mul_right, gcd_complement h]

theorem primitive_class (ha : 0 < a) (h : 2*a ≤ G) :
    (G / G.gcd (2*a)) * (G.choose a).gcd (alpha G a) = G.choose a := by
  have hg := Nat.gcd_pos_of_pos_left (2*a) (show 0 < G by omega)
  apply Nat.eq_of_mul_eq_mul_left hg
  rw [← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _), scaled_gcd ha h]

def period (G a : ℕ) := (G-2*a-1) * (G / G.gcd (2*a))

/-- The period itself follows by taking the full common divisor as
projection degree. Smaller allowed projection degrees give integer multiples. -/
theorem mark_factor (ha : 0 < a) (h : 2*a ≤ G) (hd : 0 < δ)
    (hc : δ ∣ G.choose a) (he : δ ∣ alpha G a)
    (pairs : δ * v = (a+1) * completions G a) :
    v = period G a * ((G.choose a).gcd (alpha G a) / δ) := by
  apply Nat.eq_of_mul_eq_mul_left hd
  rw [pairs, total_marks, mul_left_comm δ, Nat.mul_div_cancel' (Nat.dvd_gcd hc he),
    period, mul_assoc, primitive_class ha h]

theorem mark_bound (ha : 0 < a) (h : 2*a+2 ≤ G) (hd : 0 < δ)
    (hc : δ ∣ G.choose a) (he : δ ∣ alpha G a)
    (pairs : δ * v = (a+1) * completions G a) :
    0 < period G a ∧ period G a ∣ v ∧ period G a ≤ v := by
  have pos : 0 < G := by omega
  have hg := Nat.gcd_pos_of_pos_left (2*a) pos
  have step : 0 < period G a :=
    Nat.mul_pos (by omega) (Nat.div_pos (Nat.le_of_dvd pos (Nat.gcd_dvd_left _ _)) hg)
  have eq := mark_factor ha (by omega) hd hc he pairs
  have cp := Nat.choose_pos (show a ≤ G by omega)
  have pg := Nat.gcd_pos_of_pos_left (alpha G a) cp
  have hp := Nat.div_pos (Nat.le_of_dvd pg (Nat.dvd_gcd hc he)) hd
  have dv : period G a ∣ v := ⟨_, eq⟩
  exact ⟨step, dv, Nat.le_of_dvd (eq.symm ▸ Nat.mul_pos step hp) dv⟩

end MarkedSecants
