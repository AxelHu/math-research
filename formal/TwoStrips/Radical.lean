import TwoStrips.LiftRecurrence

/-!
# The finite radical of a recurrence

No quotient algebra is needed. Degree below r leaves enough room for
one more shift, by evaluating the product in the two possible orders.
A least-degree primitive annihilator then divides every annihilator of
degree at most r by integral leading-term cancellation.
-/

open Polynomial
open scoped Polynomial

namespace TwoStrips
noncomputable section

variable {r : ℕ} {p f g : ℤ[X]} {x : ℕ → ℝ}

def moment (r : ℕ) (x : ℕ → ℝ) (p : ℤ[X]) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (r+1), x (n+j) * (p.coeff j : ℝ)

def Annihilates (r : ℕ) (x : ℕ → ℝ) (p : ℤ[X]) : Prop :=
  ∀ n < r, moment r x p n = 0

theorem moment_constant (s : ℤ) (n : ℕ) :
    moment r x (C s * f) n = (s : ℝ) * moment r x f n := by
  unfold moment
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by simp [mul_left_comm]

theorem Annihilates.constant (hf : Annihilates r x f) (s : ℤ) :
    Annihilates r x (C s * f) := by
  intro n hn
  rw [moment_constant, hf n hn, mul_zero]

theorem Annihilates.prim (hf : Annihilates r x f) (hf₀ : f ≠ 0) :
    Annihilates r x f.primPart := by
  have h : (f.content : ℝ) ≠ 0 := by
    exact_mod_cast (mt content_eq_zero_iff.mp hf₀)
  intro n hn
  have he : moment r x (C f.content * f.primPart) n = 0 := by
    rw [← f.eq_C_content_mul_primPart]
    exact hf n hn
  rw [moment_constant] at he
  exact (mul_eq_zero.mp he).resolve_left h

theorem Annihilates.sub (hf : Annihilates r x f) (hg : Annihilates r x g) :
    Annihilates r x (f-g) := by
  intro n hn
  have he : moment r x (f-g) n = moment r x f n - moment r x g n := by
    unfold moment
    simp only [coeff_sub, Int.cast_sub, mul_sub, Finset.sum_sub_distrib]
  rw [he, hf n hn, hg n hn, sub_zero]

theorem swap_moments (r : ℕ) (x : ℕ → ℝ) (p f : ℤ[X]) :
    (∑ i ∈ Finset.range (r+1), moment r x f i * (p.coeff i : ℝ)) =
      ∑ j ∈ Finset.range (r+1), moment r x p j * (f.coeff j : ℝ) := by
  simp only [moment, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.add_comm i j, mul_right_comm]

theorem Annihilates.extra (hp : Annihilates r x p) (hp₀ : p ≠ 0)
    (hpdeg : p.natDegree = r) (hf : Annihilates r x f)
    (hdeg : f.natDegree < r) : moment r x f r = 0 := by
  have h₁ : (∑ i ∈ Finset.range r, moment r x f i * (p.coeff i : ℝ)) = 0 :=
    Finset.sum_eq_zero fun i hi => by rw [hf i (Finset.mem_range.mp hi), zero_mul]
  have h₂ : (∑ i ∈ Finset.range r, moment r x p i * (f.coeff i : ℝ)) = 0 :=
    Finset.sum_eq_zero fun i hi => by rw [hp i (Finset.mem_range.mp hi), zero_mul]
  have h := swap_moments r x p f
  rw [Finset.sum_range_succ, Finset.sum_range_succ, h₁, h₂,
    coeff_eq_zero_of_natDegree_lt hdeg, Int.cast_zero, mul_zero, zero_add, zero_add] at h
  have hc : (p.coeff r : ℝ) ≠ 0 := by
    rw [← hpdeg]
    exact_mod_cast (leadingCoeff_ne_zero.mpr hp₀)
  exact (mul_eq_zero.mp h).resolve_right hc

theorem Annihilates.shift (hp : Annihilates r x p) (hp₀ : p ≠ 0)
    (hpdeg : p.natDegree = r) (hf : Annihilates r x f)
    (hdeg : f.natDegree < r) : Annihilates r x (X * f) := by
  intro n hn
  have he : moment r x f (n+1) = 0 := by
    rcases (show n+1 ≤ r by omega).eq_or_lt with h|h
    · rw [h]
      exact hp.extra hp₀ hpdeg hf hdeg
    · exact hf _ h
  unfold moment at he ⊢
  rw [Finset.sum_range_succ, coeff_eq_zero_of_natDegree_lt hdeg, Int.cast_zero,
    mul_zero, add_zero] at he
  rw [Finset.sum_range_succ', coeff_X_mul_zero, Int.cast_zero, mul_zero, add_zero]
  refine Eq.trans ?_ he
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coeff_X_mul, Nat.add_right_comm n 1 j, Nat.add_assoc n j 1]

theorem Annihilates.shifts (hp : Annihilates r x p) (hp₀ : p ≠ 0)
    (hpdeg : p.natDegree = r) (hf : Annihilates r x f)
    (hf₀ : f ≠ 0) {n : ℕ} (hn : f.natDegree+n ≤ r) :
    Annihilates r x (X^n * f) := by
  induction n with
  | zero => simpa using hf
  | succ n ih =>
    rw [pow_succ', mul_assoc]
    apply hp.shift hp₀ hpdeg (ih (by omega))
    rw [natDegree_X_pow_mul _ hf₀]
    omega

theorem primitive_cancel_constant (hf : f.IsPrimitive) (hg : g ≠ 0)
    {c : ℤ} (hc : c ≠ 0) (h : f ∣ C c * g) : f ∣ g := by
  have hne := mul_ne_zero (C_ne_zero.mpr hc) hg
  rw [← hf.dvd_primPart_iff_dvd hne, primPart_mul hne,
    (isUnit_primPart_C c).dvd_mul_left, hf.dvd_primPart_iff_dvd hg] at h
  exact h

/-- Minimal integral kernel vectors can be made primitive. The proof
uses the degree-decreasing cancellation step for primitive polynomials. -/
theorem minimal_dvd (hp : Annihilates r x p) (hp₀ : p ≠ 0)
    (hpdeg : p.natDegree = r) (hf : Annihilates r x f) (hprim : f.IsPrimitive)
    (hmin : ∀ g : ℤ[X], g ≠ 0 → Annihilates r x g → f.natDegree ≤ g.natDegree) :
    f ∣ p := by
  classical
  by_contra hnot
  have hex : ∃ n : ℕ, ∃ g : ℤ[X], g.natDegree = n ∧ n ≤ r ∧
      Annihilates r x g ∧ ¬ f ∣ g :=
    ⟨r, p, hpdeg, le_rfl, hp, hnot⟩
  obtain ⟨g, hgdeg, hn, hg, hnd⟩ := Nat.find_spec hex
  have hg₀ : g ≠ 0 := fun hz => hnd (hz.symm ▸ dvd_zero f)
  have hfg := hmin g hg₀ hg
  have hgpos : 0 < g.natDegree := by
    by_contra! hz
    rw [eq_C_of_natDegree_le_zero (hfg.trans hz), isPrimitive_iff_content_eq_one,
      content_C, normalize_eq_one] at hprim
    rw [eq_C_of_natDegree_le_zero (hfg.trans hz), ← dvd_content_iff_C_dvd] at hnd
    exact hnd (hprim.dvd)
  have hsm := natDegree_cancelLeads_lt_of_natDegree_le_natDegree hfg hgpos
  have hc : Annihilates r x (f.cancelLeads g) := by
    rw [cancelLeads, tsub_eq_zero_iff_le.mpr hfg, pow_zero, mul_one, mul_assoc]
    exact (hg.constant _).sub ((hp.shifts hp₀ hpdeg hf hprim.ne_zero (by omega)).constant _)
  have hcdvd : f ∣ f.cancelLeads g := by
    by_contra hn'
    exact Nat.find_min hex (hsm.trans_eq hgdeg) ⟨_, rfl, by omega, hc, hn'⟩
  rw [cancelLeads, tsub_eq_zero_iff_le.mpr hfg, pow_zero, mul_one] at hcdvd
  have hdiv := dvd_add hcdvd (dvd_mul_left f (C g.leadingCoeff * X^(g.natDegree-f.natDegree)))
  rw [sub_add_cancel] at hdiv
  exact hnd (primitive_cancel_constant hprim hg₀ (leadingCoeff_ne_zero.mpr hprim.ne_zero) hdiv)

/-- A singular recurrence has a primitive proper divisor annihilating
all the same initial rows. No hypotheses on multiplicities are needed. -/
theorem proper_annihilator (hp : Annihilates r x p) (hp₀ : p ≠ 0)
    (hpdeg : p.natDegree = r) (hf : Annihilates r x f) (hf₀ : f ≠ 0)
    (hdeg : f.natDegree < r) :
    ∃ g : ℤ[X], g.IsPrimitive ∧ g.natDegree < r ∧ g ∣ p ∧ Annihilates r x g := by
  classical
  have hex : ∃ n : ℕ, ∃ q : ℤ[X], q.natDegree = n ∧ q ≠ 0 ∧ Annihilates r x q :=
    ⟨_, f, rfl, hf₀, hf⟩
  obtain ⟨q, hqd, hq₀, hq⟩ := Nat.find_spec hex
  have hmin : ∀ g : ℤ[X], g ≠ 0 → Annihilates r x g → q.primPart.natDegree ≤ g.natDegree := by
    intro g hg₀ hg
    rw [natDegree_primPart, hqd]
    exact Nat.find_min' hex ⟨g, rfl, hg₀, hg⟩
  exact ⟨q.primPart, q.isPrimitive_primPart, (hmin f hf₀ hf).trans_lt hdeg,
    minimal_dvd hp hp₀ hpdeg (hq.prim hq₀) q.isPrimitive_primPart hmin, hq.prim hq₀⟩

end
end TwoStrips
