import SparseReturns.Difference

/-!
# Word translations in a double window
-/

open TwoStrips FibreEntropy

namespace SparseReturns
noncomputable section

abbrev Square (M : ℕ) := Fin M × Fin M

variable {M h i j m : ℕ}

def scale (t : Square M) : ℕ := 2^t.1.val*3^t.2.val

def value (z : ℝ) (t : Square M) : ℝ := Int.fract ((scale t : ℝ)*z)

def letters (M L : ℕ) (x : ℝ) (t : Square M) := cell L ((scale t : ℝ)*x)

def shift (u v : Square M) : Square (2*M) :=
  (⟨u.1+v.1, by omega⟩, ⟨u.2+v.2, by omega⟩)

theorem shift_injective (v : Square M) :
    Function.Injective (fun u : Square M => shift u v) := by
  intro u u' he
  have h₁ := congrArg (fun t => t.1.val) he
  have h₂ := congrArg (fun t => t.2.val) he
  simp only [shift] at h₁ h₂
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

theorem scale_shift (u v : Square M) : scale (shift u v) = scale u * scale v := by
  simp only [shift, scale, pow_add]
  ring

def step (hi : h*i < M) (hj : h*j < M) (s : Fin (h+1)) : Square M :=
  (⟨s.val*i, lt_of_le_of_lt (Nat.mul_le_mul_right i (by omega)) hi⟩,
   ⟨s.val*j, lt_of_le_of_lt (Nat.mul_le_mul_right j (by omega)) hj⟩)

theorem scale_step (hi : h*i < M) (hj : h*j < M) (s : Fin (h+1)) :
    scale (step hi hj s) = (2^i * 3^j)^s.val := by
  simp only [step, scale, mul_pow, ← pow_mul, mul_comm s.val]

theorem scale_division {z : ℝ} (hz : IntegralReal (m*z)) (s : ℕ) :
    IntegralReal (m*(s*z)) := by
  obtain ⟨a, ha⟩ := hz
  refine ⟨(s : ℤ)*a, ?_⟩
  rw [mul_left_comm, ha]
  push_cast
  rfl

theorem integral_scale {z : ℝ} (hz : IntegralReal z) (s : ℕ) :
    IntegralReal (s*z) := by
  obtain ⟨a, ha⟩ := hz
  exact ⟨(s : ℤ)*a, by rw [ha]; push_cast; rfl⟩

theorem cancel_scale {z : ℝ} {s : ℕ}
    (hc : m.Coprime s) (hm : IntegralReal (m*z)) (hs : IntegralReal (s*z)) :
    IntegralReal z := by
  obtain ⟨a, ha⟩ := hm
  obtain ⟨b, hb⟩ := hs
  have h : IsCoprime (m : ℤ) (s : ℤ) := hc.isCoprime
  obtain ⟨u,v,huv⟩ := h
  have hr : (u : ℝ)*m+(v : ℝ)*s=1 := by exact_mod_cast huv
  refine ⟨u*a+v*b, ?_⟩
  push_cast
  rw [← ha, ← hb]
  linear_combination -z*hr

theorem translate_value {z : ℝ} {u u' : Square M} (v : Square M)
    (hu : value z u = value z u') :
    value z (shift u v) = value z (shift u' v) := by
  have h : IntegralReal ((scale u:ℝ)*z-scale u'*z) := Int.fract_eq_fract.mp hu
  unfold value
  apply Int.fract_eq_fract.mpr
  rw [scale_shift, scale_shift, Nat.cast_mul, Nat.cast_mul]
  have ht := integral_scale h (scale v)
  rw [mul_sub, mul_left_comm (scale v : ℝ), mul_left_comm (scale v : ℝ),
    ← mul_assoc, ← mul_assoc] at ht
  exact ht

theorem cancel_value {z : ℝ} (hz : IntegralReal (m*z))
    (hm : m.Coprime 6) {u v v' : Square M}
    (h : value z (shift u v) = value z (shift u v')) :
    value z v = value z v' := by
  have h₂ : m.Coprime 2 := hm.of_dvd_right (by decide)
  have h₃ : m.Coprime 3 := hm.of_dvd_right (by decide)
  have hc : m.Coprime (scale u) := (h₂.pow_right _).mul_right (h₃.pow_right _)
  apply Int.fract_eq_fract.mpr
  apply cancel_scale hc
  · rw [mul_sub]
    obtain ⟨a,ha⟩ := scale_division hz (scale v)
    obtain ⟨b,hb⟩ := scale_division hz (scale v')
    exact ⟨a-b, by rw [ha,hb,Int.cast_sub]⟩
  · have ht : IntegralReal ((scale (shift u v):ℝ)*z-scale (shift u v')*z) :=
      Int.fract_eq_fract.mp h
    rw [scale_shift, scale_shift, Nat.cast_mul, Nat.cast_mul] at ht
    convert ht using 1
    ring

end
end SparseReturns
