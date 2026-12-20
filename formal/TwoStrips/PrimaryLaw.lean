import TwoStrips.Primary
import TwoStrips.Translation

/-!
# Two consequences of a low-energy rational law

The same arithmetic applies before and after an arbitrary integer
multiplier, even when the multiplier kills an entire primary part.
-/

namespace TwoStrips
noncomputable section

theorem point_separation {y : ℝ} {n : ℕ} (hn : 0 < n)
    (h : IntegralReal (n*y)) (hy : ¬ IntegralReal y) :
    1 ≤ (n : ℝ)^2 * sqDist y := by
  obtain ⟨m,hm⟩ := h
  have h' : IntegralReal (n*centered y) :=
    ⟨m-(n : ℤ)*round y, by unfold centered; push_cast; rw [← hm]; ring⟩
  by_contra! hs
  have he : |(n : ℝ)*centered y| < 1 := by
    have hh : |(n : ℝ)*centered y|^2 < 1 := by
      rw [sq_abs, mul_pow]
      exact hs
    nlinarith
  have hc := (mul_eq_zero.mp (h'.eq_zero he)).resolve_left (by positivity)
  exact hy ⟨round y, sub_eq_zero.mp hc⟩

namespace OrbitLaw

variable {Ω : Type} [Fintype Ω] {P Q d e b c n : ℕ}

theorem image_separation (μ : OrbitLaw P Q d Ω) {u : ℤ}
    (hn : 0 < n) (h : (d : ℤ) ∣ (n : ℤ)*u) (hnot : ¬ (d : ℤ) ∣ u) :
    1 ≤ (n : ℝ)^2 * μ.imageEnergy u := by
  unfold imageEnergy
  rw [← μ.mean_smul, ← μ.mean_const 1]
  apply μ.mean_mono
  intro x hx
  apply point_separation hn
  · simpa [mul_assoc] using (hx _).mpr h
  · exact mt (hx _).mp hnot

theorem trivial_lower (μ : OrbitLaw P Q d Ω) (hd : 2 ≤ d) :
    1 ≤ (d : ℝ)^2 * μ.energy := by
  rw [← μ.image_one]
  apply μ.image_separation (by omega) (by simp)
  have hn : ¬ d ∣ 1 := by
    intro h
    have := Nat.le_of_dvd (by decide : 0 < 1) h
    omega
  exact_mod_cast hn

variable (μ : OrbitLaw P (2*P+1) (e*b) Ω)

theorem primary_divisibility (he : Supported e (P+1)) (hb : b.Coprime (P+1))
    (l : ℕ) (hjump : ∀ n, b ∣ c*jump P (l*n))
    (hE : μ.imageEnergy c < 1/32) :
    e ∣ c*(4*(P+1)*l) := by
  by_contra hnot
  obtain ⟨m,h₁,h₂⟩ := square_zero_step he hb l hjump hnot
  have hm : (2*P+1)^(2*m) = 1+jump P m := by
    unfold jump
    have := Nat.one_le_pow (2*m) (2*P+1) (by omega)
    omega
  linarith [μ.translation_cost hm h₁ h₂]

theorem primary_bound (he : Supported e (P+1)) (hb : b.Coprime (P+1))
    (hq : (2*P+1).Coprime b) (hE : μ.energy < 1/32) :
    e ∣ 4*(P+1)*b.totient := by
  have h₁ : μ.imageEnergy (1 : ℕ) < 1/32 := by simpa [image_one] using hE
  simpa using μ.primary_divisibility he hb b.totient
    (fun n => by simpa using complement_divides_jump hq n) h₁

theorem primary_clear_nat (he : Supported e (P+1)) (hb : b.Coprime (P+1))
    (hc : b ∣ c) (hE : μ.imageEnergy c < 1/64) :
    e*b ∣ (P+1)*c := by
  have h₁ := μ.primary_divisibility he hb 1 (fun _ => dvd_mul_of_dvd_left hc _)
    (show μ.imageEnergy c < 1/32 by linarith)
  obtain ⟨j,hj⟩ := he
  have hcop := Nat.Coprime.coprime_dvd_left hj (hb.symm.pow_left j)
  have h₂ : e*b ∣ 4*((P+1)*c) := by
    apply hcop.mul_dvd_of_dvd_of_dvd
    · convert h₁ using 1
      ring
    · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hc _) _
  by_contra hnot
  have h := μ.image_separation (u := ((P : ℤ)+1)*c) (by decide : 0 < 4)
    (by exact_mod_cast h₂) (by exact_mod_cast hnot)
  push_cast at h
  linarith [μ.image_grid (c : ℤ)]

theorem primary_clear (he : Supported e (P+1)) (hb : b.Coprime (P+1))
    {u : ℤ} (hc : (b : ℤ) ∣ u) (hE : μ.imageEnergy u < 1/64) :
    ((e*b : ℕ) : ℤ) ∣ ((P : ℤ)+1)*u := by
  have h₁ : (b : ℤ) ∣ (u.natAbs : ℤ) := by
    rw [Int.natCast_natAbs]
    rcases le_or_gt 0 u with h|h
    · rwa [abs_of_nonneg h]
    · rwa [abs_of_neg h, dvd_neg]
  have h₂ : μ.imageEnergy u.natAbs < 1/64 := by
    rw [Int.natCast_natAbs]
    rcases le_or_gt 0 u with h|h
    · rwa [abs_of_nonneg h]
    · rwa [abs_of_neg h, μ.image_neg]
  have hd := μ.primary_clear_nat he hb (Int.natCast_dvd_natCast.mp h₁) h₂
  have hd' : ((e*b : ℕ) : ℤ) ∣ ((P : ℤ)+1)*(u.natAbs : ℤ) := by exact_mod_cast hd
  rw [Int.natCast_natAbs] at hd'
  rcases le_or_gt 0 u with h|h
  · rwa [abs_of_nonneg h] at hd'
  · rwa [abs_of_neg h, mul_neg, dvd_neg] at hd'

theorem primary_nontrivial (he : Supported e (P+1)) (hb : b.Coprime (P+1))
    (hb₀ : 0 < b) (hnot : ¬ e*b ∣ P+1) (hE : μ.energy < 1/64) : 2 ≤ b := by
  by_contra! h
  have hh : b ∣ 1 := by have : b = 1 := by omega
                        simp [this]
  have he' : μ.imageEnergy (1 : ℕ) < 1/64 := by simpa [image_one] using hE
  exact hnot (by simpa using μ.primary_clear_nat he hb hh he')

end OrbitLaw
end
end TwoStrips
