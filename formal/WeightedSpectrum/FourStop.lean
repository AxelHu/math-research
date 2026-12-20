import WeightedSpectrum.FourCover

/-! A finite stopping tree for the original letters. Its truncation can
be chosen before considering any path. The same tree also carries the
subprobability used to estimate the group costs. -/

noncomputable section
namespace WeightedSpectrum.Four.System
open Letter Finset
variable (S : System)

/-- Stop when the remaining resolution has fallen to one, or when
the supplied recursion depth is exhausted. -/
def stops : ℕ → ℝ → Finset Word
  | 0, _ => {[]}
  | n+1, R => if R ≤ 1 then {[]} else alphabet.biUnion fun e =>
      (stops n (R * S.factor e)).image (List.cons e)

theorem stops_step {R : ℝ} (hR : 1 < R) (n : ℕ) (f : Word → ℝ) :
    ∑ w ∈ S.stops (n+1) R, f w =
      ∑ e ∈ alphabet, ∑ w ∈ S.stops n (R * S.factor e), f (e :: w) := by
  rw [stops, if_neg hR.not_ge, sum_biUnion]
  · refine sum_congr rfl fun _ _ => sum_image ?_
    exact fun _ _ _ _ h => (List.cons.inj h).2
  · intro e _ e' _ he
    apply disjoint_left.mpr
    intro w hw hw'
    obtain ⟨_, _, rfl⟩ := mem_image.mp hw
    obtain ⟨_, _, heq⟩ := mem_image.mp hw'
    exact he (List.cons.inj heq).1.symm

theorem stops_decompose {R : ℝ} {n : ℕ} {w : Word} (hR : 1 < R)
    (hw : w ∈ S.stops (n+1) R) :
    ∃ e ∈ alphabet, ∃ u ∈ S.stops n (R * S.factor e), w = e :: u := by
  rw [stops, if_neg hR.not_ge] at hw
  obtain ⟨e, he, hw'⟩ := mem_biUnion.mp hw
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hw'
  exact ⟨e, he, u, hu, rfl⟩

theorem stops_length {R : ℝ} {n : ℕ} {w : Word} (hw : w ∈ S.stops n R) :
    w.length ≤ n := by
  induction n generalizing w R with
  | zero =>
    have h : w = [] := by simpa [stops] using hw
    simp [h]
  | succ n ih =>
    by_cases hR : R ≤ 1
    · have h : w = [] := by simpa [stops, hR] using hw
      simp [h]
    obtain ⟨e, he, v, hv, rfl⟩ := S.stops_decompose (lt_of_not_ge hR) hw
    exact Nat.succ_le_succ (ih hv)

theorem stops_weight {f : Letter → ℝ} (hf : ∀ e, 0 ≤ f e)
    (hs : ∑ e ∈ alphabet, f e ≤ 1) (n : ℕ) (R : ℝ) :
    ∑ w ∈ S.stops n R, weight f w ≤ 1 := by
  induction n generalizing R with
  | zero => simp [stops]
  | succ n ih =>
    by_cases hR : R ≤ 1
    · simp [stops, hR]
    rw [S.stops_step (lt_of_not_ge hR)]
    refine (sum_le_sum ?_).trans hs
    intro e _
    simp only [weight_cons, ← mul_sum]
    exact mul_le_of_le_one_right (hf e) (ih _)

theorem stops_scale {n : ℕ} {R : ℝ} (hR : 1 ≤ S.b * R)
    (hN : R * S.rate^n ≤ 1) {w : Word} (hw : w ∈ S.stops n R) :
    R * weight S.factor w ≤ 1 ∧
    1 ≤ (S.b * R) * weight S.factor w := by
  induction n generalizing R w with
  | zero =>
    have he : w = [] := by simpa [stops] using hw
    simpa [he] using And.intro hN hR
  | succ n ih =>
    by_cases hs : R ≤ 1
    · have he : w = [] := by simpa [stops, hs] using hw
      simpa [he] using And.intro hs hR
    have hpos : 1 < R := lt_of_not_ge hs
    obtain ⟨e, _, v, hv, rfl⟩ := S.stops_decompose hpos hw
    obtain ⟨_, he, hf⟩ := S.factor_bounds e
    have hr : 1 ≤ (S.b : ℝ) * (R * S.factor e) := by
      rw [mul_left_comm]
      exact one_le_mul_of_one_le_of_one_le hpos.le hf
    have hr0 : 0 ≤ S.rate := by linarith [S.rate_bounds.1]
    have hn : R * S.factor e * S.rate^n ≤ 1 := by
      rw [pow_succ', ← mul_assoc] at hN
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he
        (zero_le_one.trans hpos.le)) (by positivity)).trans hN
    simpa only [weight_cons, mul_assoc] using ih hr hn hv

theorem has_depth : ∃ n : ℕ, 2*S.rate^n ≤ 1 := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show 0 ≤ S.rate by linarith [S.rate_bounds.1]) S.rate_bounds.2
  obtain ⟨n,hn⟩ := (h.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))).exists
  exact ⟨n, by linarith⟩

def depth : ℕ := S.has_depth.choose

theorem dyadic_stops (t : ℕ) {w : Word} (hw : w ∈ S.stops (S.depth*t) (2^t)) :
    (2 : ℝ)^t * weight S.factor w ≤ 1 ∧
    1 ≤ (S.b * (2 : ℝ)^t) * weight S.factor w := by
  have hb : (1 : ℝ) ≤ S.b := by linarith [S.a_ge,S.a_lt]
  refine S.stops_scale (one_le_mul_of_one_le_of_one_le hb (one_le_pow₀ (by norm_num))) ?_ hw
  rw [pow_mul, ← mul_pow]
  have hr0 : 0 ≤ S.rate := by linarith [S.rate_bounds.1]
  exact pow_le_one₀ (by positivity) S.has_depth.choose_spec

end WeightedSpectrum.Four.System
