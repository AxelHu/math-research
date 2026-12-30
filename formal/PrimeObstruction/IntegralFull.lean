import PrimeObstruction.Permutation

/-! # The universal integral obstruction for words on the full permutation table -/

noncomputable section
namespace PrimeObstruction.Integral

open MvPolynomial Finset

variable {ι σ R : Type*} [CommRing R]

lemma area_finset (n : ℕ) (Z V : ι → R) (w : Signed ι) (Y : σ → ι → R)
    (s : Finset σ) :
    area n Z (∑ i ∈ s, Y i) V w = ∑ i ∈ s, area n Z (Y i) V w := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using area_scale n Z V V (0 : R) w
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi, area_add, ih]

lemma score_map {S : Type*} [CommRing S] (r : R →+* S)
    (w : Signed ι) (f : ι → R) : r (score w f) = score w (r ∘ f) := by
  induction w with
  | nil => simp [score]
  | cons i w ih =>
    simp only [score, List.map_cons, List.sum_cons, map_add] at ih ⊢
    rw [ih]
    cases i.2 <;> simp

variable [Fintype σ] [DecidableEq σ] {t : ℕ} {l : Signed (Symbol σ)}

lemma inputs_sum :
    (inputs R : Symbol σ → MvPolynomial σ R) =
      ∑ i : σ, (X i : MvPolynomial σ R) • (evenDir R i + oddDir R i) := by
  funext x
  cases x <;> simp [inputs, sum_apply, evenDir, oddDir, basis]

lemma matching_sum (h : PassesFull R (t+1) l) (i : σ) :
    ∑ j : σ, X j * (matchingData h).B j i =
      area t (inputs R) (inputs R) (oddDir R i) l := by
  have e := area_finset t (inputs R) (oddDir R i) l
    (fun j => (X j : MvPolynomial σ R) • (evenDir R j + oddDir R j)) univ
  rw [← inputs_sum] at e
  simpa only [area_scale, matching_B] using e.symm

lemma inputs_scalar (h : PassesFull R (t+1) l) (n : ℕ) (hn : n ≤ t) :
    scalar (inputs R) l n = unitSeries (MvPolynomial σ R) n := by
  have eq : (inputs R : Symbol σ → MvPolynomial σ R) =
      X ∘ permutation (Equiv.refl σ) := by
    funext x
    cases x <;> rfl
  rw [eq]
  exact passes_scalar _ _ (full_passes h _) _ n hn

/-- The coefficient at every second-family row is the negative of k.
Only this half of the count hypothesis is needed for divisibility. -/
def OddCounts (k : R) (l : Signed (Symbol σ)) : Prop :=
  ∀ i : σ, score l (basis R (.inr i)) = -k

omit [Fintype σ] in
lemma signed_term {k : R} (hk : OddCounts k l) (t : ℕ) (i : σ) :
    score l (fun j => oddDir R i j * (-inputs R j)^t) =
      C ((-1 : R)^(t+1) * k) * X i ^ t := by
  have he : (fun j => oddDir R i j * (-inputs R j)^t) =
      fun j => (-(X i : MvPolynomial σ R))^t * oddDir R i j := by
    funext j
    cases j with
    | inl x => simp [oddDir, basis]
    | inr x =>
      by_cases hx : x = i <;> simp [hx, oddDir, basis, inputs]
  have hh : score l (oddDir R i) = C (-k) := by
    have hh := score_map (C : R →+* MvPolynomial σ R) l (basis R (.inr i))
    rw [basis_map, hk i] at hh
    exact hh.symm
  rw [he, score_mul, hh, map_mul, map_pow, map_neg, map_neg, map_one, neg_pow, pow_succ]
  ring

theorem matching_euler {k : R} (h : PassesFull R (t+1) l) (hk : OddCounts k l) (i : σ) :
    C ((-1 : R)^(t+1) * k) * X i ^ t =
      (∑ j : σ, X j * (matchingData h).B j i) +
        C ((t+1 : ℕ) : R) * (matchingData h).O i := by
  rw [matching_sum, area_score _ _ _ _ (inputs_scalar h), signed_term hk, map_natCast]
  change _ = _ + _ * upper t (inputs R) (oddDir R i) l
  ring

theorem permutation_dvd [IsDomain R] (h₂ : (2 : R) ≠ 0)
    {k : R} (h : PassesFull R (t+1) l) (hk : OddCounts k l)
    (hs : t+1 < Fintype.card σ) : ((t+1 : ℕ) : R) ∣ k := by
  have h₀ := (matchingData h).universal hs h₂ ((t+1 : ℕ) : R) _
    (matching_degree h) (matching_euler h hk)
  have h₁ := dvd_mul_of_dvd_right h₀ ((-1 : R)^(t+1))
  rwa [← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul] at h₁

theorem integral_permutation_dvd {k : ℤ} (h : PassesFull ℤ (t+1) l)
    (hk : OddCounts k l) (hs : t+1 < Fintype.card σ) : ((t+1 : ℕ) : ℤ) ∣ k :=
  permutation_dvd (by decide) h hk hs


/-- Convenience form for the least common multiple of all tested degrees. -/
theorem dvd_at {k : ℤ} {c d : ℕ} (h : PassesFull ℤ c l)
    (hk : OddCounts k l) (hs : c < Fintype.card σ)
    (hd : 0 < d) (hc : d ≤ c) : (d : ℤ) ∣ k := by
  cases d with
  | zero => omega
  | succ t =>
    exact integral_permutation_dvd
      (fun π labels hn ht => h π labels hn (ht.trans hc)) hk (hc.trans_lt hs)

end PrimeObstruction.Integral
