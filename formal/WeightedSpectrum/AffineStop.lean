import WeightedSpectrum.AffineWeights

/-! A finite stopping tree for the original letters. Its truncation can
be chosen before considering any path. The same tree also carries the
subprobability used to estimate the group costs. -/

noncomputable section
namespace WeightedSpectrum.Affine.System
open Letter Finset
variable (S : System)

/-- Stop when the remaining resolution has fallen to one, or when
the supplied recursion depth is exhausted. -/
def stops : ℕ → ℝ → Finset Word
  | 0, _ => {[]}
  | n+1, R => if R ≤ 1 then {[]} else S.alphabet.biUnion fun e =>
      (stops n (R * S.factor e)).image (List.cons e)

theorem stops_step {R : ℝ} (hR : 1 < R) (n : ℕ) (f : Word → ℝ) :
    ∑ w ∈ S.stops (n+1) R, f w =
      ∑ e ∈ S.alphabet, ∑ w ∈ S.stops n (R * S.factor e), f (e :: w) := by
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
    ∃ e ∈ S.alphabet, ∃ u ∈ S.stops n (R * S.factor e), w = e :: u := by
  rw [stops, if_neg hR.not_ge] at hw
  obtain ⟨e, he, hw'⟩ := mem_biUnion.mp hw
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hw'
  exact ⟨e, he, u, hu, rfl⟩

theorem stops_valid {R : ℝ} {n : ℕ} {w : Word} (hw : w ∈ S.stops n R) :
    S.Valid w ∧ w.length ≤ n := by
  induction n generalizing w R with
  | zero =>
    have h : w = [] := by simpa [stops] using hw
    simp [h]
  | succ n ih =>
    by_cases hR : R ≤ 1
    · have h : w = [] := by simpa [stops, hR] using hw
      simp [h]
    obtain ⟨e, he, v, hv, rfl⟩ := S.stops_decompose (lt_of_not_ge hR) hw
    obtain ⟨hv', hn⟩ := ih hv
    exact ⟨(S.valid_cons _ _).mpr ⟨S.mem_alphabet.mp he, hv'⟩, Nat.succ_le_succ hn⟩

theorem stops_weight {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u+v ≤ 1) (n : ℕ) (R : ℝ) :
    ∑ w ∈ S.stops n R, S.weight u v w ≤ 1 := by
  induction n generalizing R with
  | zero => simp [stops]
  | succ n ih =>
    by_cases hR : R ≤ 1
    · simp [stops, hR]
    rw [S.stops_step (lt_of_not_ge hR)]
    refine (sum_le_sum ?_).trans ((S.sum_mass u v).le.trans hs)
    intro e _
    simp only [S.weight_cons, ← mul_sum]
    exact mul_le_of_le_one_right (S.letterMass_nonneg hu hv e) (ih _)

theorem stops_tilt {α : ℝ} (hα : 0 ≤ α) (hβ : α ≤ 1) (test : S.UpperTest α)
    (n : ℕ) (R : ℝ) :
    ∑ w ∈ S.stops n R, S.budget (highs w) (lows w)^16 *
      S.ratio (highs w) (lows w)^11 * S.weight α (1-α) w ≤ 1 := by
  obtain ⟨hu, hv⟩ := S.tilts_nonneg hα hβ
  simpa only [S.tilt_identity] using S.stops_weight hu hv test n R

end WeightedSpectrum.Affine.System
