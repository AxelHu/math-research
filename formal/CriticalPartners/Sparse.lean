import CriticalPartners.Growth

/-! Sparse subsequences at the zero-dimensional endpoint. Both the new
and omitted bits belong to the very same support as the fair law. -/

noncomputable section

namespace CriticalPartners

open Filter Real Finset
open scoped Topology

theorem unbounded_free {D : ℕ} {t τ : ℝ} {g : ℕ → ℝ}
    (hg : SourceBudget g) (ht : 0 ≤ t) (ht' : t < D) (hτ : |τ| = 1) :
    ∀ m : ℕ, ∃ i : ℕ, m ≤ i ∧ 0 < free (rate D t τ (ratio g)) i := by
  intro m
  by_contra h
  push Not at h
  let w := rate D t τ (ratio g)
  have hneg : ∀ᶠ i in atTop, (free w i : ℝ) ≤ 0 := by
    filter_upwards [eventually_ge_atTop m] with i hi
    exact_mod_cast h i hi
  obtain ⟨C, _, hc⟩ := finite_head hneg
  obtain ⟨n, hn⟩ := ((many_guarded_bits hg ht ht' hτ).eventually (eventually_gt_atTop C)).exists
  have hv : guard (ratio g n) ≤ 1 :=
    rpow_le_one (hg.ratio_pos n).le (SourceBudget.ratio_le g _) (by norm_num)
  have hs : 0 ≤ ∑ i ∈ Ico 0 n, (free w i : ℝ) := by positivity
  exact (not_lt.mpr ((mul_le_of_le_one_right hs hv).trans (hc _))) hn

/-- The next included bit fits the tolerance required after each prefix.
An omitted active bit is inserted between successive included ones. -/
theorem sparse_subsequence {P : ℕ → Prop}
    (hP : ∀ m : ℕ, ∃ i : ℕ, m ≤ i ∧ P i) {tol : ℕ → ℝ} (htol : ∀ n, 0 < tol n) :
    ∃ a b : ℕ → ℕ, StrictMono a ∧ StrictMono b ∧ Disjoint (Set.range a) (Set.range b) ∧
      ∀ i, P (a i) ∧ P (b i) ∧ i ^ 2 ≤ a i ∧ a i < b i ∧ b i < a (i + 1) ∧
      ((1 : ℝ)/2) ^ a (i+1) < tol i := by
  let pick (n : ℕ) := (hP n).choose
  have hstep (n : ℕ) : n ≤ pick n ∧ P (pick n) := (hP n).choose_spec
  have ht (i : ℕ) : ∃ m : ℕ, ∀ n ≥ m, ((1 : ℝ)/2) ^ n < tol i :=
    eventually_atTop.mp ((tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)).eventually_lt_const (htol i))
  let next (i prev : ℕ) := max (pick (prev + 1) + 1) (max ((i + 1) ^ 2) (ht i).choose)
  let a : ℕ → ℕ := Nat.rec (pick 0) (fun i prev => pick (next i prev))
  let b (i : ℕ) := pick (a i + 1)
  have hnext (i : ℕ) : next i (a i) ≤ a (i + 1) ∧ P (a (i + 1)) := hstep _
  have hleft (i : ℕ) : a i < b i := (hstep (a i + 1)).1
  have hright (i : ℕ) : b i < a (i + 1) := (le_max_left _ _).trans (hnext i).1
  have ha : StrictMono a := strictMono_nat_of_lt_succ
    (fun i => (hleft i).trans (hright i))
  have hb : StrictMono b := strictMono_nat_of_lt_succ
    (fun i => (hright i).trans (hleft (i + 1)))
  refine ⟨a, b, ha, hb, ?_, fun i => ?_⟩
  · apply Set.disjoint_left.mpr
    rintro _ ⟨i, rfl⟩ ⟨j, he⟩
    rcases le_or_gt i j with hij | hij
    · exact ((ha.monotone hij).trans_lt (hleft j)).ne he.symm
    · exact ((hright j).trans_le (ha.monotone hij)).ne he
  · have haux (j : ℕ) := (le_max_right _ _).trans (hnext j).1
    refine ⟨?_, (hstep _).2, ?_, hleft i, hright i,
      (ht i).choose_spec _ ((le_max_right _ _).trans (haux i))⟩
    · cases i with
      | zero => exact (hstep _).2
      | succ j => exact (hnext j).2
    · cases i with
      | zero => simp
      | succ j => exact (le_max_left _ _).trans (haux j)

/-- At dimension zero the fair law still passes the positive window test,
and a disjointly interlaced infinite subsequence remains available. -/
theorem endpoint_bits {D : ℕ} {τ : ℝ} {g : ℕ → ℝ}
    (hg : SourceBudget g) (hD : 0 < D) (hτ : |τ| = 1)
    {tol : ℕ → ℝ} (htol : ∀ n, 0 < tol n) :
    LargeWindows D 0 τ g (fun _ => 2⁻¹) 1 ∧
    ∃ a b : ℕ → ℕ, StrictMono a ∧ StrictMono b ∧ Disjoint (Set.range a) (Set.range b) ∧
      ∀ i, 0 < free (rate D 0 τ (ratio g)) (a i) ∧ 0 < free (rate D 0 τ (ratio g)) (b i) ∧
        i ^ 2 ≤ a i ∧ a i < b i ∧ b i < a (i + 1) ∧ ((1 : ℝ)/2) ^ a (i+1) < tol i := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  exact ⟨all_windows hg le_rfl hD' analyticAt_const rfl hτ (by norm_num) (fair_sign _ _),
    sparse_subsequence (unbounded_free hg le_rfl hD' hτ) htol⟩

end CriticalPartners
