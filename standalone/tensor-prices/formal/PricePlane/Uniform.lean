module

public import PricePlane.Certificates

/-!
# Uniform errors with moving dimensions

For each desired precision a fixed split depth works for all sufficiently
large scales. After fixing the geometry and the cost of one addition, all
sufficiently large powers work. The coefficient and the threshold on the
scale are independent of the number and dimensions of the active labels.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Plane
open Real Filter

variable {I : Type*} [DecidableEq I] [Fintype I]

omit [DecidableEq I] in
theorem Geometry.mass_bound (G : Geometry I) (lam : ℝ) {K R err : ℝ}
    (h : ∀ i, G.l i ≤ K * R) (he : err ≤ log 2) (s : ℕ) :
    (∑ i, G.cap i) / 2^(s+1) +
        ((s : ℝ)+1) * (lam * (∑ i, log (G.d i)) + Fintype.card I * err) ≤
      (K * R / 2^(s+1) + ((s : ℝ)+1) * (lam+1)) * ∑ i, log (G.d i) := by
  have hd (i : I) : log 2 ≤ log (G.d i) :=
    log_le_log (by norm_num) (by exact_mod_cast G.size i)
  have hc : (∑ i, G.cap i) ≤ K * R * ∑ i, log (G.d i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h i)
      ((log_nonneg (by norm_num)).trans (hd i))
  have hm : Fintype.card I * err ≤ ∑ i, log (G.d i) := by
    simpa using (Finset.sum_le_sum (s := Finset.univ) fun i _ => he.trans (hd i))
  exact (add_le_add (div_le_div_of_nonneg_right hc (by positivity))
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hm) (by positivity))).trans_eq (by ring)

theorem scale_choice {ε : ℝ} (hε : 0 < ε) (K lam : ℝ) :
    ∃ s : ℕ, ∀ᶠ R : ℝ in atTop,
      K * R / 2^(s+1) + ((s : ℝ)+1) * (lam+1) ≤ ε * R := by
  obtain ⟨s,hs⟩ := pow_unbounded_of_one_lt (K / ε) (show (1 : ℝ) < 2 by norm_num)
  refine ⟨s,?_⟩
  have h1 := (div_lt_iff₀ hε).mp hs
  filter_upwards [eventually_ge_atTop (0 : ℝ),
    eventually_ge_atTop (((s : ℝ)+1) * (lam+1) / (ε/2))] with R hR hr
  have ha : K * R / 2^(s+1) ≤ ε / 2 * R := by
    apply (div_le_iff₀ (by positivity)).mpr
    rw [pow_succ]
    exact (mul_le_mul_of_nonneg_right h1.le hR).trans_eq (by ring)
  linarith [(div_le_iff₀ (by positivity : 0 < ε/2)).mp hr]

theorem uniform_interpolation {ε : ℝ} (hε : 0 < ε) (K lam : ℝ) :
    ∃ s : ℕ, ∀ᶠ R : ℝ in atTop, ∀ G : Geometry I, (∀ i, G.l i ≤ K * R) →
      ∀ merge : ℝ, ∀ᶠ n : ℕ in atTop,
      ∀ (t : I → ℝ) (T : Table I) (q : Law I), (∀ i, t i ∈ Set.Icc 0 1) →
        Caps G.cap T → marginal q = t →
        ∃ z, Runs G n t (fun i => G.fee lam i + merge / n) T (rounds I s) z ∧
          z ≤ q.mean T + ε * R * ∑ i, log (G.d i) := by
  obtain ⟨s,hs⟩ := scale_choice hε K lam
  refine ⟨s,?_⟩
  filter_upwards [hs] with R hr
  intro G h merge
  have h2 : 0 < log 2 := log_pos (by norm_num)
  obtain ⟨N,hN⟩ := exists_nat_gt (merge / log 2)
  filter_upwards [eventually_gt_atTop N] with n hn
  have hp : 0 < n := Nat.zero_lt_of_lt hn
  have he : merge / n ≤ log 2 := by
    rw [div_le_iff₀ (by positivity),mul_comm]
    apply (div_le_iff₀ h2).mp
    exact hN.le.trans (by exact_mod_cast hn.le)
  intro t T q ht hc hm
  obtain ⟨z,hz,hb⟩ := joint_interpolation hp ht hc q hm s lam (merge / n)
  refine ⟨z,hz,hb.trans ?_⟩
  rw [add_assoc]
  refine add_le_add le_rfl ((G.mass_bound lam h he s).trans ?_)
  apply mul_le_mul_of_nonneg_right hr
  exact Finset.sum_nonneg fun i _ => log_nonneg
    (by exact_mod_cast (show 1 ≤ G.d i from le_trans (by decide) (G.size i)))

end PhasePrices.Plane
