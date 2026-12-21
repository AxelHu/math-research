import CutOverlaps.NaturalPoint

noncomputable section

/-! A nonnegative fraction of the spelling surprise
inherits convergence of its mean from pointwise
convergence and the mean of the full surprise.
No uniform lower bound for word masses is used. -/

open MeasureTheory Filter Topology
namespace CutOverlaps.Dictionary.Natural

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F G : ℕ → Ω → ℝ} {a b : ℝ}

theorem lower_mean (it : ∀ n, Integrable (F n) P) (nn : ∀ n x, 0 ≤ F n x)
    (lim : ∀ᵐ x ∂P, Tendsto (fun n => F n x) atTop (𝓝 a))
    {u : ℝ} (lt : u < a) :
    ∀ᶠ n : ℕ in atTop, u < ∫ x, F n x ∂P := by
  let f (n : ℕ) (x : Ω) := min (F n x) |a|
  have finite (n) : Integrable (f n) P := (it n).inf (integrable_const _)
  have small (n) : ∀ᵐ x ∂P, ‖f n x‖ ≤ |a| := by
    refine ae_of_all _ fun x => ?_
    rw [Real.norm_of_nonneg (le_min (nn n x) (abs_nonneg a))]
    exact min_le_right _ _
  have tends : ∀ᵐ x ∂P, Tendsto (fun n => f n x) atTop (𝓝 a) := by
    filter_upwards [lim] with x hx
    simpa only [f,min_eq_left (le_abs_self a)] using
      (hx.min (tendsto_const_nhds (x := |a|)))
  have h := tendsto_integral_of_dominated_convergence (F := f) (f := fun _ => a)
    (fun _ => |a|) (fun n => (finite n).aestronglyMeasurable) (integrable_const _) small tends
  rw [integral_const,probReal_univ,one_smul] at h
  filter_upwards [h.eventually_const_lt lt] with n hn
  exact hn.trans_le (integral_mono (finite n) (it n) fun _ => min_le_left _ _)

theorem mean_limit (it : ∀ n, Integrable (F n) P) (jt : ∀ n, Integrable (G n) P)
    (nn : ∀ n x, 0 ≤ F n x) (le : ∀ n x, F n x ≤ G n x)
    (lim : ∀ᵐ x ∂P, Tendsto (fun n => F n x) atTop (𝓝 a))
    (all : ∀ᵐ x ∂P, Tendsto (fun n => G n x) atTop (𝓝 b))
    (total : Tendsto (fun n => ∫ x, G n x ∂P) atTop (𝓝 b)) :
    Tendsto (fun n => ∫ x, F n x ∂P) atTop (𝓝 a) := by
  apply tendsto_order.mpr
  refine ⟨fun _ lt => lower_mean it nn lim lt,?_⟩
  intro t gt
  let H := fun n x => G n x - F n x
  have left : ∀ᵐ x ∂P, Tendsto (fun n => H n x) atTop (𝓝 (b-a)) := by
    filter_upwards [all,lim] with x h k
    exact h.sub k
  obtain ⟨c,low,high⟩ := exists_between gt
  have lo := lower_mean (F := H) (fun n => (jt n).sub (it n))
    (fun n x => sub_nonneg.mpr (le n x)) left (sub_lt_sub_left low b)
  filter_upwards [lo,total.eventually_lt_const (lt_add_of_pos_right b (sub_pos.mpr high))]
    with n l u
  unfold H at l
  rw [integral_sub (jt n) (it n)] at l
  linarith only [l,u]

end CutOverlaps.Dictionary.Natural

/-! The genuine natural-word entropy converges in
mean at the same rate as its pointwise information.
Only the mass of the exact image measure is used. -/

open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
namespace CutOverlaps.Dictionary.Natural
open Transfer Cells

variable {A K : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    [Nonempty A] [Fintype K] {p : Process A} {s : A → RatioMark K} {c : A → Space K}
    {r : ClockRange s} {norm : Layout.normalized s c} {D : ℝ}

theorem scores (p : Process A) (s : A → RatioMark K) (c : A → Space K)
    (n : ℕ) : surprise p s c n = score p.law univ (word s c n) (trivialCells A) :=
  funext fun x => (one_score p _ x).symm

omit [MeasurableSingletonClass A] [Fintype A] [Nonempty A] in
theorem normal (p : Process A) (X : Cells (Path A)) (n : ℕ) :
    (∫ x, score p.law univ X (trivialCells A) x / n ∂p.law) = entropyOf p X / n := by
  rw [integral_div,entropyOf,entropy,setIntegral_univ]

theorem below (hp : p.Positive) (s : A → RatioMark K) (c : A → Space K)
    (n : ℕ) (x : Path A) : surprise p s c n x ≤ information p n x := by
  apply bit_order (p.cylinder_pos hp (block 0 n x))
  exact measureReal_mono fun y hy => (word_at s c n x y).mpr (depends _ _ _ hy)

theorem mean_equation (hp : p.Positive) (exactDim : Ball.Exact (image r norm p) D) :
    Tendsto (fun n : ℕ => charge s c p n/n) atTop (𝓝 (D*chi p s)) := by
  let F := fun n x => surprise p s c n x/n
  let G := fun n x => information p n x/n
  have eq (n : ℕ) : G n = fun x => score p.law univ (words A n) (trivialCells A) x / n :=
    funext fun x => by rw [word_score p n x]
  have it (n) : Integrable (F n) p.law := by
    unfold F
    rw [scores]
    exact (score_integrable _ _ _ _).div_const _
  have jt (n) : Integrable (G n) p.law := by
    rw [eq]
    exact (score_integrable _ _ _ _).div_const _
  have nn (n x) : 0 ≤ F n x := by
    have pr := (measureReal_mono (μ := p.law)
      (subset_univ ((word s c n).atPoint x))).trans_eq probReal_univ
    exact div_nonneg (bits_nonneg measureReal_nonneg pr) (Nat.cast_nonneg n)
  have le (n x) : F n x ≤ G n x :=
    div_le_div_of_nonneg_right (below hp s c n x) (Nat.cast_nonneg n)
  have total : Tendsto (fun n => ∫ x, G n x ∂p.law) atTop (𝓝 (Information.sourceRate p)) :=
    (Information.ordinary_rate p).congr fun n => by rw [eq,normal]
  have done := mean_limit it jt nn le (point_limit hp exactDim)
    (Information.spelling p) total
  exact done.congr fun n => by unfold F charge; rw [scores,normal]

theorem estimate_of_exact (hp : p.Positive) (exactDim : Ball.Exact (image r norm p) D) :
    estimate p s c (D*chi p s) := by
  intro ε pos
  have lim := mean_equation hp exactDim
  filter_upwards [lim.eventually_lt_const (lt_add_of_pos_right _ pos),eventually_gt_atTop 0]
    with n h pn
  exact ((div_lt_iff₀ (by exact_mod_cast pn : 0 < (n:ℝ))).mp h).le

end CutOverlaps.Dictionary.Natural
