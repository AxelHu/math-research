import FibreEntropy.Record
import TwoStrips.Layer

/-!
# Labelling the irreducible factors of a short integral relation

Starting with the coefficient box from #258, we take a minimum-cost
divisor to discard the two possible exceptional roots. A finite index
type labels prime factors with multiplicity, including constant primes.
-/

open Polynomial Real TwoStrips
open scoped Polynomial

namespace FibreEntropy
noncomputable section

variable {a d : ℕ} {U : ℤ} {p : ℤ[X]} {T : ℝ}

theorem degree_cost (a : ℕ) (hp : p ≠ 0) :
    (p.natDegree : ℝ) * scale a ≤ weight a p :=
  le_add_of_nonneg_right (Real.log_nonneg (int_mahler_lower hp))

theorem cost_nonneg (ha : 2 ≤ a) (hp : p ≠ 0) : 0 ≤ weight a p := by
  have h : 0 < scale a := by linarith [scale_ge_one ha]
  exact le_trans (by positivity) (degree_cost a hp)

theorem cost_dvd (ha : 2 ≤ a) (hp : p ≠ 0) {g : ℤ[X]} (hg : g ∣ p) :
    weight a g ≤ weight a p := by
  obtain ⟨f, rfl⟩ := hg
  rw [weight_mul a (left_ne_zero_of_mul hp) (right_ne_zero_of_mul hp)]
  exact le_add_of_nonneg_right (cost_nonneg ha (right_ne_zero_of_mul hp))

theorem factor_cost (ha : 2 ≤ a) (hp : Irreducible p) (U : ℤ) :
    1/2 ≤ weight a p ∧
    (scale a ≤ weight a p ∨
      0 < (p.eval U).natAbs ∧ log ((p.eval U).natAbs : ℝ) ≤ weight a p) := by
  have hA := scale_ge_one ha
  rcases Nat.eq_zero_or_pos p.natDegree with hd|hd
  · let c := p.coeff 0
    have he : p = C c := eq_C_of_natDegree_eq_zero hd
    have hc : c ≠ 0 := fun hz => hp.ne_zero (he.trans (by simp [hz]))
    have h₂ : 2 ≤ c.natAbs := by
      have hne := Int.natAbs_pos.mpr hc
      have hnu : c.natAbs ≠ 1 := fun h => hp.not_isUnit
        (he.symm ▸ (Int.isUnit_iff_natAbs_eq.mpr h).map C)
      omega
    have hlo : (2 : ℝ) ≤ c.natAbs := by exact_mod_cast h₂
    have hM : (c.natAbs : ℝ) ≤ (complexPoly p).mahlerMeasure := by
      have hl := int_leading_bound p
      rw [leadingCoeff, hd] at hl
      simpa [c] using hl
    have hv : p.eval U = c := by rw [he, eval_C]
    have hw : log (c.natAbs : ℝ) ≤ weight a p := by
      unfold weight
      rw [hd, Nat.cast_zero, zero_mul, zero_add]
      exact Real.log_le_log (by linarith) hM
    rw [hv]
    refine ⟨?_, Or.inr ⟨by omega, hw⟩⟩
    linarith [Real.log_two_gt_d9, Real.log_le_log (by norm_num : (0 : ℝ) < 2) hlo]
  · have h : scale a ≤ weight a p := by
      have h₁ : (1 : ℝ) ≤ p.natDegree := by exact_mod_cast hd
      exact (le_mul_of_one_le_left (by linarith) h₁).trans (degree_cost a hp.ne_zero)
    exact ⟨by linarith, Or.inl h⟩

def side (a d : ℕ) : ℝ := √(max (scale a) (log (2*(d : ℝ))) * scale a) / scale a

theorem side_bounds (ha : 2 ≤ a) (hd : 2 ≤ d) :
    1 ≤ side a d ∧
    scale a * side a d ^ 2 = max (scale a) (log (2*(d : ℝ))) ∧
    log d ≤ scale a * side a d ^ 2 := by
  have hA : 0 < scale a := by linarith [scale_ge_one ha]
  let t := max (scale a) (log (2*(d : ℝ)))
  have ht : scale a ≤ t := le_max_left _ _
  have hsq := Real.sq_sqrt (show 0 ≤ t * scale a from mul_nonneg (by linarith) hA.le)
  have he : scale a * side a d ^ 2 = t := by
    change scale a * (√(t*scale a)/scale a)^2 = t
    rw [div_pow, hsq]
    field_simp
  refine ⟨?_,he,?_⟩
  · unfold side
    rw [one_le_div hA]
    exact (Real.le_sqrt hA.le (by positivity)).mpr (by
      change scale a ^2 ≤ t * scale a
      nlinarith)
  · rw [he]
    exact (Real.log_le_log (by positivity : 0 < (d : ℝ)) (show (d : ℝ) ≤ 2*d by
      linarith [Nat.cast_nonneg (α := ℝ) d])).trans (le_max_right _ _)

theorem short_polynomial (ha : 2 ≤ a) (hd : 2 ≤ d) (U : ℤ) :
    ∃ p : ℤ[X], LeastRelation a d U p ∧ weight a p ≤ 8*scale a*side a d := by
  let t := max (scale a) (log (2*(d : ℝ)))
  let s := √(t*scale a)
  let r := ⌈s/scale a⌉₊
  let M := ⌈exp s⌉₊
  have hA := scale_ge_one ha
  have hA₀ : 0 < scale a := by linarith
  obtain ⟨hs,hr,h₁,h₂⟩ := box_geometry (s := s) (r := r) hA
    (show scale a ≤ t from le_max_left _ _) rfl rfl
  have hcard := box_cardinality (M := M) (by omega : 0 < d)
    ((show log (2*(d : ℝ)) ≤ t from le_max_right _ _).trans h₁) rfl
  obtain ⟨g,hg₀,hdiv,hgd,hgc⟩ := integer_collision hr (by omega) hcard U
  have hw := box_height ha hs h₂ rfl hg₀ hgd hgc
  obtain ⟨p,h,hp⟩ := least_divisor hg₀ hdiv a
  refine ⟨p,h,hp.trans (hw.trans ?_)⟩
  change 5*s ≤ 8*scale a*(s/scale a)
  rw [mul_assoc, mul_div_cancel₀ _ hA₀.ne']
  linarith

variable {ι : Type*} [DecidableEq ι] {F : ι → ℤ[X]} {s : Finset ι}

def values (U : ℤ) (F : ι → ℤ[X]) (i : ι) : ℕ := ((F i).eval U).natAbs
def costs (a : ℕ) (F : ι → ℤ[X]) (i : ι) : ℝ := weight a (F i)

theorem costs_prod (a : ℕ) (hF : ∀ i, Irreducible (F i)) (s : Finset ι) :
    weight a (∏ i ∈ s, F i) = ∑ i ∈ s, costs a F i := by
  induction s using Finset.induction_on with
  | empty =>
    simp [weight, complexPoly]
  | @insert i s hi ih =>
    have hne : ∏ j ∈ s, F j ≠ 0 := Finset.prod_ne_zero_iff.mpr
      (fun j _ => (hF j).ne_zero)
    rw [Finset.prod_insert hi, Finset.sum_insert hi, weight_mul a (hF i).ne_zero hne, ih]
    rfl

theorem values_prod (U : ℤ) (F : ι → ℤ[X]) (s : Finset ι) :
    ((∏ i ∈ s, F i).eval U).natAbs = ∏ i ∈ s, values U F i := by
  rw [Polynomial.eval_prod]
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Int.natAbs_mul, ih]
    rfl

structure Family (a d : ℕ) (U : ℤ) (F : ι → ℤ[X]) (s : Finset ι) : Prop where
  irr : ∀ i, Irreducible (F i)
  zero : ∀ i, (F i).eval 0 ≠ 0
  one : ∀ i, a = 2 → (F i).eval 1 ≠ 0
  divides : d ∣ ∏ i ∈ s, values U F i
  small : ∑ i ∈ s, costs a F i ≤ 8*scale a*side a d

theorem exists_family (ha : 2 ≤ a) (hd : 2 ≤ d) (hU : IsCoprime (d : ℤ) U)
    (hcrit : a = 2 → IsCoprime (d : ℤ) (U-1)) :
    ∃ n : ℕ, ∃ F : Fin n → ℤ[X], Family a d U F Finset.univ := by
  classical
  obtain ⟨p,hp,hcost⟩ := short_polynomial ha hd U
  obtain ⟨s, hs, he⟩ := UniqueFactorizationMonoid.exists_prime_factors p hp.ne
  let F := s.toList.get
  have hF : ∀ i, Irreducible (F i) := by
    intro i
    have hm : F i ∈ s.toList := List.get_mem _ _
    exact (hs _ (by simpa using hm)).irreducible
  have heq : (∏ i, F i) = s.prod := by
    rw [← List.prod_ofFn, List.ofFn_get, Multiset.prod_toList]
  have hprod : (∏ i, F i) ∣ p := heq.symm ▸ he.dvd
  have hne : ∀ i, ∀ z : ℤ, IsCoprime (d : ℤ) (U-z) → (F i).eval z ≠ 0 := by
    intro i z hc hz
    obtain ⟨q,hq⟩ := (Finset.dvd_prod_of_mem F (Finset.mem_univ i)).trans hprod
    apply hp.eval_ne ha hc
    rw [hq, eval_mul, hz, zero_mul]
  refine ⟨_, F, hF, fun i => hne i 0 (by simpa using hU),
    fun i he' => hne i 1 (hcrit he'), ?_, ?_⟩
  · rw [← values_prod, ← Int.natAbs_natCast d, Int.natAbs_dvd_natAbs]
    obtain ⟨q, hq⟩ := he.symm.dvd
    rw [heq, hq, eval_mul]
    exact dvd_mul_of_dvd_left hp.divides _
  · rw [← costs_prod a hF]
    exact (cost_dvd ha hp.ne hprod).trans hcost

end
end FibreEntropy
