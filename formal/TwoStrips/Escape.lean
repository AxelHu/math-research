import TwoStrips.Energy

/-!
# Small, numerator-independent sets of escape times

The order d is allowed to determine the set of times. Both its cardinality
and the sum of the two indices at each time are at most the stated budget.
-/

open Real
open scoped Finset

namespace TwoStrips
noncomputable section

def Admissible (P a d : ℕ) : Prop :=
  2 ≤ d ∧ d.Coprime P ∧ d.Coprime (a*P+1) ∧ (a = 2 → d.Coprime (P+1))

def budget (a D : ℕ) : ℕ := ⌈10000000000 * log (2*(D : ℝ)) / scale a⌉₊

def strips (L m : ℕ) : Finset (ℕ × ℕ) :=
  let s := Finset.range (L+4*m+1)
  let t := Finset.range (4*m+1)
  (s ×ˢ t) ∪ (t ×ˢ s)

def iteratePair (P Q : ℕ) (ij : ℕ × ℕ) : ℕ := P^ij.1 * Q^ij.2

variable {P Q d a D L m : ℕ} {x : ℝ}

theorem mem_strips {i j : ℕ} :
    (i,j) ∈ strips L m ↔
      (i ≤ L+4*m ∧ j ≤ 4*m) ∨ (i ≤ 4*m ∧ j ≤ L+4*m) := by
  simp [strips]

theorem strips_card (L m : ℕ) : (strips L m).card ≤ 2*(L+4*m+1)*(4*m+1) := by
  unfold strips
  dsimp only
  apply (Finset.card_union_le _ _).trans
  rw [Finset.card_product, Finset.card_product, Finset.card_range, Finset.card_range]
  exact le_of_eq (by ring)

theorem strips_time {ij : ℕ × ℕ} (h : ij ∈ strips L m) :
    ij.1+ij.2 ≤ 2*(L+4*m+1)*(4*m+1) := by
  have h₁ : ij.1+ij.2 ≤ 2*(L+4*m+1) := by
    rcases ij with ⟨i,j⟩
    rw [mem_strips] at h
    dsimp
    omega
  exact h₁.trans (Nat.le_mul_of_pos_right _ (by omega))

theorem strips_budget {w : ℝ} (ha : 2 ≤ a) (hdd : d ≤ D) (hd : 2 ≤ d)
    (ht : scale a ≤ log (2*(d : ℝ))) (hw : scale a/2 ≤ w)
    (hcost : w^2 ≤ 64*log (2*(d : ℝ))*scale a)
    (hm : m = stripWidth a w) (hL : L = windowLength (log (2*(d : ℝ))) w) :
    2*(L+4*m+1)*(4*m+1) ≤ budget a D := by
  have hA : 0 < scale a := by linarith [scale_ge_one ha]
  have hlog := Real.log_le_log (by positivity : 0 < 2*(d : ℝ))
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hdd : (d : ℝ) ≤ D) (by norm_num))
  have ht₀ : 0 < log (2*(D : ℝ)) := by linarith
  have hu := area_bound ha ht hw hcost hm hL
  have hs : 2*((L : ℝ)+4*m+1)*(4*m+1) ≤
      10000000000 * log (2*(D : ℝ)) / scale a := by
    rw [le_div_iff₀ hA]
    apply le_of_mul_le_mul_left _ (by positivity : 0 < ((a : ℝ)+2)^2)
    linarith [mul_le_mul_of_nonneg_left hlog (sq_nonneg (a : ℝ)),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) a) ht₀.le]
  have hh : 2*((L : ℝ)+4*m+1)*(4*m+1) ≤ (budget a D : ℝ) := hs.trans (Nat.le_ceil _)
  exact_mod_cast hh

theorem orbit_grid_abs (P Q : ℕ) (ij : ℕ × ℕ) (x : ℝ) :
    |orbitGrid P Q x ij.1 ij.2| = |centered ((iteratePair P Q ij : ℝ)*x)| := by
  apply (sq_eq_sq₀ (abs_nonneg _) (abs_nonneg _)).mp
  rw [sq_abs, sq_abs, site_sq]
  simp only [site, sqDist, iteratePair, Nat.cast_mul, Nat.cast_pow]

theorem HasOrder.multiply (hx : HasOrder d x) {u : ℕ} (h : d.Coprime u) :
    HasOrder d ((u : ℝ)*x) := by
  intro v
  rw [← mul_assoc, ← Int.cast_natCast (R := ℝ) u, ← Int.cast_mul, hx]
  have hc : IsCoprime (d : ℤ) (u : ℤ) :=
    Int.isCoprime_iff_gcd_eq_one.mpr (by rw [Int.gcd_natCast_natCast]; exact h)
  exact ⟨hc.dvd_of_dvd_mul_right, fun hh => dvd_mul_of_dvd_left hh _⟩

theorem short_order_escape (hd : 2 ≤ d) (hx : HasOrder d x) (ha : 2 ≤ a)
    (h : log (2*(d : ℝ)) < scale a) : 1 / ((a : ℝ)+2) ≤ |centered x| := by
  have h₂ : a ≠ 2 := by
    intro he
    subst a
    simp [scale] at h
    exact h.not_ge (log_two_mul' hd)
  rw [scale, if_neg h₂] at h
  have hlt : 2*(d : ℝ) < a :=
    (Real.log_lt_log_iff (by positivity) (by positivity)).mp h
  have hz : ¬ IntegralReal x := by
    intro h₁
    have hdiv : (d : ℤ) ∣ 1 := (hx 1).mp (by simpa using h₁)
    have hdiv' : d ∣ 1 := by exact_mod_cast hdiv
    have := Nat.le_of_dvd (by decide : 0 < 1) hdiv'
    omega
  have hh : IntegralReal (d*x) := by simpa using (hx (d : ℤ)).mpr (dvd_refl _)
  have hlo := point_separation (by omega : 0 < d) hh hz
  have he : 1 ≤ (d : ℝ)*|centered x| := by
    have hs : 1 ≤ ((d : ℝ)*|centered x|)^2 := by rw [mul_pow, sq_abs]; exact hlo
    nlinarith [show 0 ≤ (d : ℝ)*|centered x| by positivity]
  rw [div_le_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_right (by linarith : (d : ℝ) ≤ a+2)
    (abs_nonneg (centered x))]

theorem escape_times (ha : 2 ≤ a) (hd : Admissible P a d) (hdd : d ≤ D) :
    ∃ B : Finset (ℕ × ℕ), B.card ≤ budget a D ∧
      (∀ ij ∈ B, ij.1+ij.2 ≤ budget a D) ∧
      ∀ x, HasOrder d x → ∃ ij ∈ B,
        1 / ((a : ℝ)+2) ≤ |centered ((iteratePair P (a*P+1) ij : ℝ)*x)| := by
  obtain ⟨hd₂,hP,_,hg⟩ := hd
  rcases lt_or_ge (log (2*(d : ℝ))) (scale a) with hl|hl
  · have h₁ := log_two_mul' (show 2 ≤ D by omega)
    have hlog : 0 < log (2*(D : ℝ)) := by linarith
    have hA : 0 < scale a := by linarith [scale_ge_one ha]
    have hpos : 0 < budget a D := Nat.ceil_pos.mpr (by positivity)
    refine ⟨{(0,0)}, by simpa using hpos, ?_, ?_⟩
    · simp
    · intro x hx
      exact ⟨(0,0), by simp, by simpa [iteratePair] using short_order_escape hd₂ hx ha hl⟩
  obtain ⟨p,h,hlo,hhi⟩ := short_relation ha hd₂ (-(P : ℤ)) hl
  let m := stripWidth a (weight a p)
  let L := windowLength (log (2*(d : ℝ))) (weight a p)
  have hu := strips_budget (m := m) (L := L) ha hdd hd₂ hl hlo hhi rfl rfl
  refine ⟨strips L m, (strips_card _ _).trans hu, fun _ hij => (strips_time hij).trans hu, ?_⟩
  intro x hx
  by_contra! hn
  have hg' : GoodStrips a L m (orbitGrid P (a*P+1) x) := by
    intro i j hij
    unfold Small
    rw [orbit_grid_abs P (a*P+1) (i,j)]
    exact hn _ (mem_strips.mpr hij)
  have hUV : (a : ℤ)* (-(P : ℤ)) = 1 + (-((a*P+1 : ℕ) : ℤ)) := by push_cast; ring
  exact rational_obstruction ha hd₂ (dvd_refl d) hUV (negative_unit hP)
    (fun he => grid_unit (hg he)) hl h hhi (show m = _ from rfl)
    (show L = _ from rfl) (le_refl m) (by omega) (orbit_lifts _ _ x)
    hx (by omega : 0 < d) (by nlinarith) (dvd_mul_right _ _)
    (dvd_mul_of_dvd_left h.divides _) hg'

end
end TwoStrips
