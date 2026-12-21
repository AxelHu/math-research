import AtomPerturbations.Peak

/-! A dominated limit reads each positive multiplicity from the moments. -/

noncomputable section
namespace AtomPerturbations.Tail

open Filter Topology

theorem finite_fiber (x : Tail) (t : ℝ) : {i | x.size i = t}.Finite := by
  by_cases ht : 0 < t
  · have h := x.summable.tendsto_cofinite_zero.eventually (gt_mem_nhds ht)
    exact (eventually_cofinite.mp h).subset (fun i hi => not_lt.mpr (le_of_eq hi.symm))
  · apply Set.finite_empty.subset
    intro i hi
    exact False.elim (ht ((show x.size i = t from hi) ▸ x.pos i))

/-- Number of occurrences of a value among the positive entries. -/
def multiplicity (x : Tail) (t : ℝ) : ℕ := Nat.card {i // x.size i = t}

theorem multiplicity_eq_zero (x : Tail) {t : ℝ} (ht : ¬0 < t) : x.multiplicity t = 0 := by
  haveI : IsEmpty {i // x.size i = t} :=
    ⟨fun i => ht (i.property ▸ x.pos i.val)⟩
  simp [multiplicity]

private theorem limit_sum (x : Tail) (t : ℝ) (k : ℕ) :
    (∑' i, {j | x.size j = t}.indicator (fun _ => t ^ k) i) =
    (x.multiplicity t : ℝ) * t ^ k := by
  letI := (x.finite_fiber t).fintype
  rw [← tsum_subtype, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Nat.card_eq_fintype_card]
  rfl

variable {x y : Tail} {c t : ℝ} {k : ℕ}

/-- The limiting test gives the multiplicity times the k-th power of the size. -/
theorem test_limit (hc : 0 < c) (hx : x.Admits c t) (hk : 1 ≤ k) :
    Tendsto (fun n => x.test c t k n) atTop (𝓝 ((x.multiplicity t : ℝ) * t ^ k)) := by
  rw [← limit_sum]
  refine tendsto_tsum_of_dominated_convergence
    (f := fun n i => x.size i ^ k * peak c t (x.size i) ^ n)
    (x.summable_power hk) ?_ ?_
  · intro i
    by_cases hi : x.size i = t
    · rw [Set.indicator_of_mem (show i ∈ {j | x.size j = t} from hi)]
      simp only [hi, peak, sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero,
        sub_zero, one_pow, mul_one]
      exact tendsto_const_nhds
    · rw [Set.indicator_of_notMem (show i ∉ {j | x.size j = t} from hi)]
      have h := tendsto_pow_atTop_nhds_zero_of_lt_one (hx i) (peak_lt_one hc hi)
      simpa only [mul_zero] using h.const_mul (x.size i ^ k)
  · exact Eventually.of_forall fun n i => by
      rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (x.pos i).le _) (pow_nonneg (hx i) _))]
      exact mul_le_of_le_one_right (pow_nonneg (x.pos i).le _)
        (pow_le_one₀ (hx i) (peak_le_one hc t _))

theorem multiplicity_of_powers (hk : 1 ≤ k)
    (h : ∀ j, k ≤ j → x.power j = y.power j) (t : ℝ) :
    x.multiplicity t = y.multiplicity t := by
  by_cases ht : 0 < t
  · obtain ⟨c, hc, hx, hy⟩ := common_peak x y ht
    have he : (fun n => x.test c t k n) = (fun n => y.test c t k n) :=
      funext fun n => test_eq hc hx hy hk n (fun j hj _ => h j hj)
    have hl := test_limit hc hx hk
    rw [he] at hl
    have hr := tendsto_nhds_unique hl (test_limit hc hy hk)
    exact_mod_cast mul_right_cancel₀ (pow_ne_zero k ht.ne') hr
  · rw [x.multiplicity_eq_zero ht, y.multiplicity_eq_zero ht]

/-- Power sums from any fixed positive order onward identify all
positive ratios, with repetitions and without a prescribed ordering. -/
theorem equiv_of_powers (hk : 1 ≤ k) (h : ∀ j, k ≤ j → x.power j = y.power j) :
    ∃ e : x.Index ≃ y.Index, ∀ i, y.size (e i) = x.size i := by
  classical
  have hf : ∀ t, Nonempty ({i // x.size i = t} ≃ {j // y.size j = t}) := by
    intro t
    letI : Fintype {i // x.size i = t} := (x.finite_fiber t).fintype
    letI : Fintype {i // y.size i = t} := (y.finite_fiber t).fintype
    have he := multiplicity_of_powers hk h t
    simp only [multiplicity, Nat.card_eq_fintype_card] at he
    exact ⟨Fintype.equivOfCardEq he⟩
  let e := fun t => Classical.choice (hf t)
  exact ⟨Equiv.ofFiberEquiv e, Equiv.ofFiberEquiv_map e⟩

end AtomPerturbations.Tail
