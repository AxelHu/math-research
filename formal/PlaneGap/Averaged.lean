import PlaneGap.Simultaneous
import PlaneGap.Mixture

/-! The simultaneous estimate for information averaged over an arbitrary
probability distribution of origins and a finite distribution of offsets. -/

noncomputable section

namespace PlaneGap.Shift

open Finset Real MeasureTheory

variable {I A B G R U D : Type*} [DecidableEq I] [Fintype I] [Fintype A]
  [Fintype B] [DecidableEq B] [MeasurableSpace B] [MeasurableSingletonClass B]
  [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd G] [Fintype R]
  (μ : Measure G) [IsProbabilityMeasure μ]
  (Q : Law R) (c : R → I → A → G) (V : R → View G B)
  (s : R → ℕ → Bool) (n : R → ℕ) (P : Law (I → A))

def average (x : I → A) : ℝ :=
  Q.avg fun a => ∫ r, term (c a) (V a) (mask (s a)) P 0 (n a) x r ∂μ

theorem translated_tests [Fintype U] [DecidableEq U] [Nonempty D]
    (hv : ∀ a j, Measurable ((V a).obs j)) (hp : ∀ x, 0 < P.p x)
    (b : (I → A) → U) (T : D → (I → A) → Bool)
    (C : R → ℕ → ℕ) (M K L : ℝ) (hL : 0 < L)
    (hM : ∀ a, budget (s a) (C a) (n a) ≤ M)
    (hc : ∀ (d : U → D) a r j, j < n a → s a j = true → ∀ u,
      ((view (c a) (V a) r).children (testUnion b T d) j u).card ≤ C a j) :
    ∃ bad : Finset U, (∑ u ∈ bad, parent P b u) ≤ M / L ∧
      ∀ u ∉ bad, ∀ t : D,
        surviving P b T (average μ Q c V s n P) K u t ≤ L * parent P b u / exp K := by
  apply simultaneous P b T _ K M L hL
  intro d
  apply P.exponential_mix Q _ (fun a x =>
    ∫ r, term (c a) (V a) (mask (s a)) P 0 (n a) x r ∂μ)
  intro a
  exact (exponential_average μ (c a) (V a) (hv a) P hp (s a) (C a) (n a)
    (testUnion b T d) (hc d a)).trans (hM a)

theorem translated_variance [DecidableEq A] [μ.IsAddRightInvariant]
    (hv : ∀ a j, Measurable ((V a).obs j))
    (d : I → Law A) (hp : ∀ i a, 0 < (d i).p a)
    {m : ℕ} (J : R → Groups m) :
    ∑ j ∈ range m, (Law.joint d).variance (fun x =>
      Q.avg (fun a => ∫ r, term (c a) (V a) (mask (s a)) (Law.joint d)
        ((J a).left j) ((J a).right j) x r ∂μ)) ≤
    ∑ i, ∑ a, 160 * √((d i).p a) := by
  apply Law.variance_mix_sum (Law.joint d) Q (fun a j x =>
    ∫ r, term (c a) (V a) (mask (s a)) (Law.joint d)
      ((J a).left j) ((J a).right j) x r ∂μ)
  intro a
  apply haar_variance μ (c a) (V a) (mask (s a)) (hv a) _ _ d hp (J a)
  · intro j
    unfold mask
    split <;> norm_num
  · intro j
    unfold mask
    split <;> norm_num

end PlaneGap.Shift
