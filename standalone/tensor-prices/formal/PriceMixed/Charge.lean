module
public import PriceMixed.Independent
public import PriceMixed.Degree
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

/-!
# Quantitative cost of the nonquadratic rows

We add the deficits of the moments over tests. The scalar estimate
x ≤ exp (x - 1) avoids taking logarithms of potentially zero moments.
The constant obtained by finiteness is independent of the slot sets.
-/

namespace PhasePrices.Mixed

noncomputable section
open Finset
open scoped BigOperators

variable {I J R W U V : Type*}

theorem sum_deficits [Fintype R] {x : R → ℝ} (hx : ∀ i, 0 ≤ x i)
    {L : ℝ} (hl : Real.exp (-L) ≤ ∏ i, x i) :
    ∑ i, (1 - x i) ≤ L := by
  have h : (∏ i, x i) ≤ Real.exp (-(∑ i, (1 - x i))) := by
    rw [← sum_neg_distrib, Real.exp_sum]
    refine prod_le_prod₀ (fun i _ => hx i) fun i _ => ?_
    exact le_trans (by linarith) (Real.add_one_le_exp (-(1 - x i)))
  exact neg_le_neg_iff.mp (Real.exp_le_exp.mp (hl.trans h))

/-- The total exponent multiplier after the two extra squarings. -/
def weight (a : ℕ) : ℝ := 4 * 2 ^ a

theorem fourth_exp (a : ℕ) (l : ℝ) :
    Real.exp (-(weight a * l)) = Real.exp (-(2 ^ a * l)) ^ 4 := by
  rw [← Real.exp_natCast_mul]
  congr 1
  unfold weight
  push_cast
  ring

section Single

variable [Fintype I] [Fintype J] [Fintype R] [DecidableEq I] [DecidableEq J] [DecidableEq R]
  [Fintype W] [AddCommGroup W] [Fintype U] [Fintype V]
  [AddCommGroup U] [AddCommGroup V]

/-- One final test reached at depth a. The input to this theorem
is (mixed-test), before either Cauchy--Schwarz step on the columns. -/
theorem charge_rows {A : (I → W) ≃+ (J → W)} {b : J → W}
    {f : I → W → ℂ} (hf : ∀ i, Disk (f i))
    {g : J → W → ℂ} (hg : ∀ i, Disk (g i))
    {p : U →+ (I → W)} {q : V →+ (I → W)} {j : R ↪ J}
    (hc : Columns A j p q) {a : ℕ} {l : ℝ}
    (h : Real.exp (-(2 ^ a * l)) ≤ mixed A b f g) :
    ∑ i, (1 - moment (g (j i))) ≤ weight a * l := by
  apply sum_deficits (fun _ => moment_nonneg _)
  rw [fourth_exp]
  exact (pow_le_pow_left₀ (Real.exp_pos _).le h 4).trans (mixed_product b hf hg hc)

end Single

section Family

variable {K T : Type*} [Fintype T] {Y : T → Type*}
  [∀ t, AddCommGroup (Y t)] [∀ t, Fintype (Y t)]

/-- The sum is over a fixed finite family of final tests. A label may
have different witness tests from those of every other label. -/
def loss (G : (t : T) → K → Y t → ℂ) (k : K) : ℝ :=
  ∑ t, (1 - moment (G t k))

theorem loss_pos_iff {G : (t : T) → K → Y t → ℂ}
    (hg : ∀ t k, Phase (G t k)) (k : K) :
    0 < loss G k ↔ ∃ t, ¬ Quadratic (G t k) := by
  constructor
  · intro h
    by_contra hn
    have he (t : T) : moment (G t k) = 1 :=
      (moment_eq_one_iff (hg t k)).mpr (by
        by_contra ht
        exact hn ⟨t, ht⟩)
    simp only [loss, he, sub_self, sum_const_zero, lt_self_iff_false] at h
  · rintro ⟨t, ht⟩
    refine lt_of_lt_of_le (sub_pos.mpr (moment_lt_one (hg t k) ht)) ?_
    exact single_le_sum (f := fun s => 1 - moment (G s k))
      (fun s _ => sub_nonneg.mpr (moment_le (hg s k).disk)) (mem_univ t)

/-- A common positive cost for the detected labels. This includes the
vacuous case when every label is quadratic. -/
theorem finite_gap [Fintype K] {G : (t : T) → K → Y t → ℂ}
    (hg : ∀ t k, Phase (G t k)) :
    ∃ c : ℝ, 0 < c ∧ ∀ k, (∃ t, ¬ Quadratic (G t k)) → c ≤ loss G k := by
  classical
  let S := univ.filter fun k => 0 < loss G k
  have hs (k : K) : k ∈ S ↔ 0 < loss G k := by simp [S]
  by_cases h : S.Nonempty
  · obtain ⟨k, hk, hmin⟩ := S.exists_min_image (loss G) h
    exact ⟨loss G k, (hs k).mp hk,
      fun i hi => hmin _ ((hs i).mpr ((loss_pos_iff hg i).mpr hi))⟩
  · exact ⟨1, one_pos, fun i hi =>
      (h ⟨i, (hs i).mpr ((loss_pos_iff hg i).mpr hi)⟩).elim⟩

variable [Fintype I] [Fintype J] [Fintype R] [DecidableEq I] [DecidableEq J] [DecidableEq R]

/-- Each test may have its own input factors, output translation, and
additive equivalence. The row selection and output labels are common. -/
theorem charge_family {G : (t : T) → K → Y t → ℂ}
    (hg : ∀ t k, Phase (G t k)) (label : J → K)
    (j : R ↪ J)
    (A : (t : T) → (I → Y t) ≃+ (J → Y t))
    (b : (t : T) → J → Y t)
    (p q : (t : T) → (R → Y t) →+ (I → Y t))
    (hc : ∀ t, Columns (A t) j (p t) (q t))
    (f : (t : T) → I → Y t → ℂ) (hf : ∀ t i, Disk (f t i))
    (a : T → ℕ) (l : ℝ)
    (hm : ∀ t, Real.exp (-(2 ^ a t * l)) ≤
      mixed (A t) (b t) (f t) (fun i => G t (label i))) :
    ∑ i, loss G (label (j i)) ≤ (∑ t, weight (a t)) * l := by
  unfold loss
  rw [sum_comm, sum_mul]
  exact sum_le_sum fun t _ => charge_rows (hf t) (fun i => (hg t (label i)).disk)
    (hc t) (hm t)

/-- The number of selected nonquadratic outputs is bounded by a
constant times the negative log optimum. The constant c is supplied
by finite_gap before choosing a length or the input functions. -/
theorem nonquadratic_rows {G : (t : T) → K → Y t → ℂ}
    (hg : ∀ t k, Phase (G t k)) {c : ℝ}
    (gap : ∀ k, (∃ t, ¬ Quadratic (G t k)) → c ≤ loss G k)
    (label : J → K) (j : R ↪ J)
    (bad : ∀ i, ∃ t, ¬ Quadratic (G t (label (j i))))
    (A : (t : T) → (I → Y t) ≃+ (J → Y t))
    (b : (t : T) → J → Y t)
    (p q : (t : T) → (R → Y t) →+ (I → Y t))
    (hc : ∀ t, Columns (A t) j (p t) (q t))
    (f : (t : T) → I → Y t → ℂ) (hf : ∀ t i, Disk (f t i))
    (a : T → ℕ) (l : ℝ)
    (hm : ∀ t, Real.exp (-(2 ^ a t * l)) ≤
      mixed (A t) (b t) (f t) (fun i => G t (label i))) :
    (Fintype.card R : ℝ) * c ≤ (∑ t, weight (a t)) * l := by
  refine le_trans ?_ (charge_family hg label j A b p q hc f hf a l hm)
  simpa only [sum_const, card_univ, nsmul_eq_mul] using
    (sum_le_sum (s := univ) fun i _ => gap (label (j i)) (bad i))

end Family
end
end PhasePrices.Mixed
