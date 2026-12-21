import Mathlib

/-! The polynomial tests of Theorem 4.2, for any separating real algebra.
The input set needs no uniform presentation by open sets. -/

open Set Filter Topology Metric

noncomputable section
namespace CriticalPartners.Parameters

variable {X : Type*} [PseudoMetricSpace X]

private theorem clippedDistance (U : Set X) (hU : IsOpen U) :
    ∃ d : X → ℝ, Continuous d ∧ (∀ x, d x ≤ 1) ∧
      (∀ x ∈ U, 0 < d x) ∧ ∀ x ∉ U, d x = 0 := by
  by_cases h : Uᶜ.Nonempty
  · refine ⟨fun x => min 1 (infDist x Uᶜ),
      continuous_const.min (continuous_infDist_pt _), fun _ => min_le_left _ _, ?_, ?_⟩
    · intro x hx
      refine lt_min zero_lt_one ((infDist_pos_iff_notMem_closure h).mp ?_)
      rwa [hU.isClosed_compl.closure_eq, notMem_compl_iff]
    · intro x hx
      simp [infDist_zero_of_mem (show x ∈ Uᶜ from hx)]
  · exact ⟨fun _ => 1, continuous_const, fun _ => le_rfl,
      fun _ _ => zero_lt_one, fun x hx => (h ⟨x, hx⟩).elim⟩

private def bump (r : ℝ) : ℝ := max 0 (min 1 (min r (3 - r)))

private theorem plateau {d : ℝ} (h : 0 < d) (h' : d ≤ 1) :
    ∃ l : ℕ, bump (l*d) = 1 := by
  refine ⟨⌈1/d⌉₊, ?_⟩
  have hlo := (div_le_iff₀ h).mp (Nat.le_ceil (1/d))
  have hhi : (⌈1/d⌉₊ : ℝ) * d < 1+d := by
    calc
      _ < (1/d + 1)*d := mul_lt_mul_of_pos_right
        (Nat.ceil_lt_add_one (by positivity)) h
      _ = 1+d := by field_simp
  have h2 : 1 ≤ 3 - (⌈1/d⌉₊ : ℝ) * d := by linarith
  rw [bump, min_eq_left (le_min hlo h2), max_eq_right zero_le_one]

private theorem lastBump (d : ℝ) :
    ∀ᶠ l : ℕ in atTop, bump (l*d) = 0 := by
  by_cases h : d ≤ 0
  · refine Eventually.of_forall fun l => max_eq_left ?_
    exact (min_le_right _ _).trans <| (min_le_left _ _).trans <|
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg l) h
  · have h' := lt_of_not_ge h
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop (3/d))] with l hl
    refine max_eq_left ((min_le_right _ _).trans ((min_le_right _ _).trans ?_))
    exact sub_nonpos.mpr ((div_le_iff₀ h').mp hl)

/-- Each hit is a plateau. Away from the set the tests vanish eventually. -/
theorem continuous_tests {E : Set X} (hE : IsGδ E) :
    ∃ f : ℕ → X → ℝ, (∀ n, Continuous (f n)) ∧ (∀ n x, f n x ∈ Icc 0 1) ∧
      (∀ x ∈ E, ∃ᶠ n in atTop, f n x = 1) ∧ ∀ x ∉ E, ∀ᶠ n in atTop, f n x = 0 := by
  obtain ⟨O, ho, he⟩ := hE.eq_iInter_nat
  let U (k : ℕ) := ⋂ i ∈ Finset.range (k+1), O i
  have hopen (k) : IsOpen (U k) := isOpen_biInter_finset (fun i _ => ho i)
  choose d hc hb hp hz using fun k => clippedDistance _ (hopen k)
  let f (n : ℕ) (x : X) := bump ((Nat.unpair n).2 * d (Nat.unpair n).1 x)
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro n
    have h := continuous_const (y := ((Nat.unpair n).2 : ℝ)) |>.mul (hc (Nat.unpair n).1)
    exact continuous_const.max (continuous_const.min (h.min (continuous_const.sub h)))
  · intro n x
    exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  · intro x hx
    rw [he, mem_iInter] at hx
    refine frequently_atTop.mpr fun k => ?_
    have h : x ∈ U k := mem_iInter₂.mpr fun i _ => hx i
    obtain ⟨l, hl⟩ := plateau (hp k x h) (hb k x)
    exact ⟨Nat.pair k l, Nat.left_le_pair _ _, by simpa [f] using hl⟩
  · intro x hx
    rw [he, mem_iInter] at hx
    obtain ⟨i, hi⟩ := not_forall.mp hx
    have hrow (k : ℕ) : ∀ᶠ n : ℕ in atTop, (Nat.unpair n).1 = k → f n x = 0 := by
      obtain ⟨L, hL⟩ := eventually_atTop.mp (lastBump (d k x))
      filter_upwards [eventually_ge_atTop (Nat.pair k L)] with n hn
      intro hk
      have hh : L ≤ (Nat.unpair n).2 := by
        by_contra! h
        have ht := Nat.pair_lt_pair_right k h
        rw [← hk, Nat.pair_unpair, hk] at ht
        exact hn.not_gt ht
      simpa only [f, hk] using hL _ hh
    have hrows : ∀ᶠ n : ℕ in atTop, ∀ k ∈ Finset.range i,
        (Nat.unpair n).1 = k → f n x = 0 :=
      (Finset.eventually_all _).mpr fun k _ => hrow k
    filter_upwards [hrows] with n hn
    by_cases h : (Nat.unpair n).1 < i
    · exact hn _ (Finset.mem_range.mpr h) rfl
    · have hm : x ∉ U (Nat.unpair n).1 := by
        intro hm
        exact hi (mem_iInter₂.mp hm i (Finset.mem_range.mpr (by omega)))
      simp [f, hz _ x hm, bump]

/-- In particular, take the algebra of restrictions of polynomials on the cube. -/
theorem algebra_tests [CompactSpace X] {E : Set X} (hE : IsGδ E)
    (A : Subalgebra ℝ C(X, ℝ)) (hA : A.SeparatesPoints) :
    ∃ p : ℕ → A, (∀ n x, (p n : C(X, ℝ)) x ∈ Icc 0 1) ∧
      (∀ x ∈ E, ∃ᶠ n in atTop, 9/10 ≤ (p n : C(X, ℝ)) x) ∧
      ∀ x ∉ E, ∀ᶠ n in atTop, (p n : C(X, ℝ)) x ≤ 1/10 := by
  obtain ⟨f, hc, hb, hp, hz⟩ := continuous_tests hE
  choose p h using fun n =>
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints A hA
      (fun x => (9/10)*f n x + 1/20)
      ((continuous_const.mul (hc n)).add continuous_const) (1/20) (by norm_num)
  have herr (n x) := abs_lt.mp (by rw [← Real.norm_eq_abs]; exact h n x :
    |(p n : C(X, ℝ)) x - ((9/10)*f n x + 1/20)| < 1/20)
  refine ⟨p, ?_, ?_, ?_⟩
  · intro n x
    obtain ⟨h₁, h₂⟩ := hb n x
    constructor <;> linarith [(herr n x).1, (herr n x).2]
  · intro x hx
    exact (hp x hx).mono fun n hn => by linarith [(herr n x).1]
  · intro x hx
    exact (hz x hx).mono fun n hn => by linarith [(herr n x).2]

end CriticalPartners.Parameters
