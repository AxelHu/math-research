import CutOverlaps.PointSource

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
namespace CutOverlaps.GridNames
open Cells

/-! ## Reading an arbitrary finite partition along the original shift

Only ergodicity of the unit shift is required. We never assume that
splicing two independent records gives a law dominated by their true
law. Histories are pulled back to the original space throughout.
-/

variable {A : Type*} [MeasurableSpace A]
    (μ : Measure (Path A)) [IsProbabilityMeasure μ]
    (ergodic : Ergodic (shift 1) μ)
    (X : Cells (Path A)) (W : ℕ → Cells (Path A))

def past (n : ℕ) := (W n).pull (shift (-(n:ℤ))) (measurable_shift _)

structure Joins : Prop where
  start : W 0 = trivialCells A
  step : ∀ n, W (n+1) = (W n).pair (Grid.moved X n)

variable {X W} (h : Joins X W)

theorem rewind (W : ℕ → Cells (Path A)) (i : ℕ) : Grid.moved (past W i) i = W i := by
  apply Cells.ext
  intro x
  ext y
  have e (z : Path A) : shift (-(i:ℤ)) (shift i z) = z := by
    funext j
    simp [MobiusOverlaps.Cuts.shift,add_assoc]
  change shift _ (shift _ y) ∈ (W i).atPoint (shift _ (shift _ x)) ↔ _
  rw [e,e]

include h in
theorem later (i : ℕ) : (W (i+1)).refines (Grid.moved (W i) 1) := by
  induction i with
  | zero =>
    rw [h.start]
    exact fun _ _ _ => mem_univ _
  | succ i ih =>
    have move (x : Path A) : shift i (shift (1:ℤ) x) = shift (↑(i+1:ℕ):ℤ) x := by
      funext j
      simp [MobiusOverlaps.Cuts.shift,add_assoc]
    intro x y hy
    rw [h.step (i+1)] at hy
    change shift 1 y ∈ (W (i+1)).atPoint (shift 1 x)
    rw [h.step i]
    refine ⟨ih x hy.1,?_⟩
    change shift i (shift 1 y) ∈ X.atPoint (shift i (shift 1 x))
    rw [move,move]
    exact hy.2

include h in
theorem nested (i j : ℕ) (le : i ≤ j) : (past W j).refines (past W i) := by
  induction j,le using Nat.le_induction with
  | base => exact fun _ => Subset.rfl
  | succ j _ ih =>
    refine refines.trans ?_ ih
    intro x y hy
    have e (z : Path A) : shift 1 (shift (-(↑(j+1:ℕ):ℤ)) z) = shift (-(j:ℤ)) z := by
      funext u
      simp only [MobiusOverlaps.Cuts.shift,Nat.cast_add,Nat.cast_one]
      congr 1
      omega
    have r := later h j (shift (-(↑(j+1:ℕ):ℤ)) x) (a := shift (-(↑(j+1:ℕ):ℤ)) y) hy
    change shift 1 _ ∈ (W j).atPoint (shift 1 _) at r
    rwa [e,e] at r

variable (X W)

def change (i : ℕ) := entropy μ univ X (past W i)

def speed := ⨅ i, change μ X W i

def cost (n : ℕ) (x : Path A) := bits (μ.real ((W n).atPoint x))

theorem lower_bound :
    BddBelow (range (change μ X W)) := by
  refine ⟨0,?_⟩
  rintro _ ⟨i,rfl⟩
  exact entropy_nonneg _ MeasurableSet.univ _ _

omit [IsProbabilityMeasure μ] in
include ergodic in
theorem preserves (i : ℕ) : MeasurePreserving (shift (i:ℤ)) μ μ := by
  simpa only [shift_iterate,mul_one] using ergodic.toMeasurePreserving.iterate i

variable {X W}
include h

theorem chain (n : ℕ) (x : Path A) :
    (∑ i ∈ Finset.range n, score μ univ (Grid.moved X i) (W i) x) = cost μ W n x := by
  induction n with
  | zero => simp [cost,h.start,trivialCells,bits]
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,cost,cost,h.step,score,pointCost,pointCost,univ_inter,univ_inter]
    ring

include ergodic

theorem mean :
    Tendsto (fun n : ℕ => entropy μ univ (W n) (trivialCells A) / n) atTop (𝓝 (speed μ X W)) := by
  have lim : Tendsto (change μ X W) atTop (𝓝 (speed μ X W)) :=
    tendsto_atTop_ciInf (fun _ _ le => entropy_mono _ MeasurableSet.univ _ (nested h _ _ le))
      (lower_bound μ X W)
  have eq (i : ℕ) : change μ X W i =
      ∫ x, score μ univ (Grid.moved X i) (W i) x ∂μ := by
    have s := pull_entropy (preserves μ ergodic i) X (past W i)
    change entropy μ univ (Grid.moved X i) (Grid.moved (past W i) i) = _ at s
    rw [rewind] at s
    simpa only [entropy,setIntegral_univ,change] using s.symm
  refine lim.cesaro.congr fun n => ?_
  simp only [eq]
  rw [← integral_finset_sum (Finset.range n) (fun i _ =>
    score_integrable μ univ (Grid.moved X i) (W i)),entropy,
    setIntegral_univ,div_eq_mul_inv,mul_comm]
  simp only [chain μ h,cost]
  simp [score,pointCost,pair,trivialCells,bits]

theorem lower {t : ℝ} (ht : t < speed μ X W) :
    ∀ᵐ x ∂μ, ∀ᶠ n : ℕ in atTop, n*t ≤ cost μ W n x := by
  let ε := (speed μ X W - t)/3
  have he : 0 < ε := by unfold ε; linarith
  obtain ⟨N,f,C,mf,it,cap,mean,low⟩ := (stable_floor μ X (nested h) he).exists
  have below : t+ε < ∫ x, f x ∂μ := by
    have b : speed μ X W ≤ entropy μ univ X (past W N) :=
      ciInf_le (lower_bound μ X W) N
    unfold ε at *
    linarith only [mean,b,ht]
  have erg := Drift.point_lower ergodic mf it (fun x => (cap x).2) below
  have good : ∀ᵐ x ∂μ, ∀ i ≥ N, f (shift i x) ≤
      score μ univ (Grid.moved X i) (W i) x := by
    apply ae_all_iff.mpr
    intro i
    by_cases hi : N ≤ i
    · filter_upwards [(preserves μ ergodic i).quasiMeasurePreserving.ae (low i hi)] with x hx
      intro _
      rw [← rewind W i]
      exact hx.trans_eq (pull_score (preserves μ ergodic i) X (past W i) x).symm
    exact ae_of_all _ fun _ hit => (hi hit).elim
  have nn := ae_all_iff.mpr (fun i => score_nonnegative μ (Grid.moved X i) (W i))
  filter_upwards [erg,good,nn] with x hx small nonneg
  have cap' : ∀ i : ℕ, f (shift (i:ℤ) x) ≤ max 0 C := fun _ => (cap _).2.trans (le_max_right _ _)
  have large := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (N * max 0 C / ε))
  filter_upwards [hx,large] with n high hn
  have a := Information.charge_initial N n (le_max_left 0 C) cap' small
  have b : (∑ i ∈ Finset.range n, if i < N then 0 else
      score μ univ (Grid.moved X i) (W i) x) ≤ cost μ W n x := by
    rw [← chain μ h]
    exact Finset.sum_le_sum fun i _ => by split; exacts [nonneg i,le_rfl]
  rw [Drift.path_total] at high
  linarith only [a,b,high,(div_le_iff₀ he).mp hn]

theorem upper {t : ℝ} (ht : speed μ X W < t) :
    ∀ᵐ x ∂μ, ∀ᶠ n : ℕ in atTop, cost μ W n x ≤ n*t := by
  obtain ⟨N,small⟩ := exists_lt_of_ciInf_lt ht
  let ε := (t - change μ X W N)/3
  have he : 0 < ε := by unfold ε; linarith only [small]
  let f := fun x => max 0 (score μ univ X (past W N) x)
  have known : ((past W N).pair X).Known f := (Known.score μ _ _).comp (max 0)
  have mean : (∫ x, f x ∂μ) = change μ X W N := by
    rw [change,entropy,setIntegral_univ]
    exact integral_congr_ae ((score_nonnegative _ _ _).mono fun _ hx => max_eq_right hx)
  have erg := Drift.point_upper ergodic known.measurable
    (known.integrable μ) (fun _ => le_max_left _ _)
    (mean.trans_lt (lt_add_of_pos_right _ he))
  let actual (i : ℕ) := score μ univ (Grid.moved X i) (W i)
  let pred (i : ℕ) := if i < N then actual i else
    score μ univ (Grid.moved X i) (Grid.moved (past W N) i)
  have quote (i : ℕ) : Quote μ (Grid.moved X i) (W i) 1 (pred i) := by
    unfold pred
    split
    · exact Quote.exact_row _ _ (fun _ => Subset.rfl)
    apply Quote.exact_row
    rw [← rewind W i]
    exact fun x _ hx => nested h N i (by omega) (shift i x) hx
  have control (n : ℕ) :
      Moment μ (profit μ (Grid.moved X) W pred n) (1^n) := by
    refine quote_moment zero_le_one (fun i _ => quote i) (fun i _ => ?_)
    rw [h.step]
    exact fun _ => Subset.rfl
  have gain := Moment.eventual zero_le_one (Real.one_lt_exp_iff.mpr (mul_pos he log_two_pos))
    (Eventually.of_forall control)
  filter_upwards [erg,gain] with x hx gx
  let C := ∑ i ∈ Finset.range N, |actual i x|
  have bound (n : ℕ) :
      (∑ i ∈ Finset.range n, pred i x) ≤ Drift.total (shift 1) f n x + C := by
    have each (i : ℕ) :
        pred i x ≤ f (shift i x) + (if i < N then |actual i x| else 0) := by
      unfold pred
      split
      · exact (le_abs_self _).trans (le_add_of_nonneg_left (le_max_left _ _))
      rw [add_zero]
      exact (pull_score (preserves μ ergodic i) X (past W N) x).le.trans (le_max_right _ _)
    rw [Drift.path_total]
    refine (Finset.sum_le_sum fun i _ => each i).trans ?_
    rw [Finset.sum_add_distrib,← Finset.sum_filter]
    exact add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg
      (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2) (fun _ _ _ => abs_nonneg _))
  have large := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (C/ε))
  filter_upwards [hx,gx,large] with n hn fee hn'
  rw [profit,Finset.sum_sub_distrib,chain μ h] at fee
  have identity : t = change μ X W N + 3*ε := by unfold ε; ring
  rw [identity]
  linarith only [bound n,hn,fee,(div_le_iff₀ he).mp hn']

/-- The pointwise and mean statements concern the same rate. -/
theorem almost_sure :
    ∀ᵐ x ∂μ, Tendsto (fun n : ℕ => cost μ W n x / n) atTop (𝓝 (speed μ X W)) :=
  Information.almost_limit (fun _ => lower μ ergodic h) (fun _ => upper μ ergodic h)

end CutOverlaps.GridNames
end
