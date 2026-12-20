import PlaneGap.Snapshot

/-! Disjoint-window concentration for translations under a probability Haar measure.
No restriction to digital translations or to a finite group is needed. -/

noncomputable section

namespace PlaneGap.Shift

open Finset Real MeasureTheory

variable {I A B G : Type*} [DecidableEq I] [Fintype I] [Fintype A]
  [DecidableEq A] [Fintype B] [DecidableEq B] [MeasurableSpace B]
  [MeasurableSingletonClass B] [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd G]
  (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsAddRightInvariant]
  (c : I → A → G) (V : View G B) (w : ℕ → ℝ)

theorem haar_variance (hv : ∀ j, Measurable (V.obs j))
    (h0 : ∀ j, 0 ≤ w j) (h1 : ∀ j, w j ≤ 1)
    (d : I → Law A) (hp : ∀ i a, 0 < (d i).p a) {m : ℕ} (D : Groups m) :
    ∑ j ∈ range m, (Law.joint d).variance (fun x =>
      ∫ r, term c V w (Law.joint d) (D.left j) (D.right j) x r ∂μ) ≤
    ∑ i, ∑ a, 160 * √((d i).p a) := by
  let n := ∑ j ∈ range m, D.right j
  have horizon (j : ℕ) (hj : j < m) : D.right j ≤ n :=
    single_le_sum (f := D.right) (fun _ _ => Nat.zero_le _) (mem_range.mpr hj)
  let k := record c V n
  have hk : Measurable k := measurable_record c V hv n
  letI := Measure.isProbabilityMeasure_map (μ := μ) hk.aemeasurable
  let S := schedule c V w h0 h1 (Law.discrete (μ.map k)) (Function.invFun k)
  have exact_score (P : Law (I → A)) (j : ℕ) (hj : j < m) (x : I → A) :
      S.score P (D.left j) (D.right j) x =
      ∫ r, term c V w P (D.left j) (D.right j) x r ∂μ :=
    Law.average_record μ hk _ (same_term c V w P _ _ n (horizon j hj) x)
  have hc : ∀ i j, j < m → ∀ x y,
      S.fixed d hp i (D.left j) (D.right j) (mix {i} x y) =
      S.fixed d hp i (D.left j) (D.right j) x := by
    intro i j hj x y
    unfold Schedule.fixed
    rw [exact_score _ _ hj, exact_score _ _ hj,
      ← integral_add_right_eq_self _ (c i (x i) - c i (y i))]
    simp only [compare_term c V w d hp i _ _ x y]
  apply le_trans _ (S.variance_selected d hp D hc)
  apply le_of_eq
  apply sum_congr rfl
  intro j hj
  congr 1
  funext x
  exact (exact_score _ j (mem_range.mp hj) x).symm

end PlaneGap.Shift
