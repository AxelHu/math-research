import CutOverlaps.SurveyParameters

noncomputable section

/-! A sparse absolute variance input on an arithmetic
progression. There is no assumption on relative grids
or on the posterior of a test word. -/

open MeasureTheory MobiusOverlaps.Cuts Finset
open scoped Classical
namespace CutOverlaps.Dictionary
open Transfer Lags

universe a₀ k₀

variable {A : Type a₀} {K : Type k₀} [MeasurableSpace A] [Nonempty A] [Fintype K]
    {p : Process A} {f : A → AddMonoid.End (Space K)}
    {c : A → Space K} {τ : A → ℝ} {γ γ' : ℝ}

def Sparse (p : Process A) (f : A → AddMonoid.End (Space K)) (c : A → Space K)
    (τ : A → ℝ) (γ : ℝ) :=
  ∀ b : ℕ, 0 < b → ∃ C : ℝ, ∀ η : ℝ, 0 < η → η < 1 →
    ∀ k : ℕ, ∃ t : ℕ, k ≤ t ∧ ∃ m : ℕ, 0 < m ∧ ∃ pn : 0 < t*b,
      ∃ a : Series p f c τ b t (Draws.plan pn m), a.Bounds C γ η η

theorem Sparse.frequent (s : Sparse p f c τ γ) (gap : γ' < γ) :
    Affine.Frequent.{a₀,a₀,k₀} p (Odds.loss K).gauge f c τ γ' := by
  intro b pb ε target k
  obtain ⟨C,sparse⟩ := s b pb
  obtain ⟨l,δ,η,pd,sd,pos,small,mask,tail,earn⟩ := Series.choose K C target gap
  obtain ⟨j,high⟩ := exists_nat_gt (1/η)
  obtain ⟨t,ht,m,pm,pn,a,h⟩ := sparse η pos small (max j k)
  have long : 1/η ≤ (t:ℝ) := high.le.trans (Nat.cast_le.mpr ((le_max_left _ _).trans ht))
  refine ⟨t,(le_max_right _ _).trans ht,m,pm,pn,Path A,inferInstance,
    a.experiment η l,a.query η l,?_⟩
  exact ⟨h.mask mask,h.tail pb pos long tail,h.earn l pos pd sd earn⟩

end CutOverlaps.Dictionary

/-! The similarity rate comparison from the measured
absolute variance input. Other geometric estimates enter
only through the displayed sparse survey hypothesis. -/

open MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Dictionary.Similarity

universe u v

variable {A : Type u} {K : Type v} [MeasurableSpace A] [Nonempty A] [Fintype A]
    [MeasurableSingletonClass A] [Fintype K] {p : Process A}
    {r : A → ℝ} {U : A → Module.End ℝ (EuclideanSpace ℝ K)}
    {c : A → EuclideanSpace ℝ K} {D : ℝ}

theorem from_sparse (hp : p.Positive)
    (positive : ∀ a, 0 < r a) (small : ∀ a, r a < 1) (zero : rateOf U p = 0)
    (survey : ∀ γ : ℝ, 0 < γ →
      D*exponent p r + γ < rateOf (Affine.letter (parts r U) c) p →
      Sparse p (parts r U) c (fun i => bits (r i)) γ) :
    rateOf (Affine.letter (parts r U) c) p ≤ D*exponent p r := by
  apply euclidean.{u,v,u} hp positive small zero
  intro γ pos gap
  obtain ⟨γ',lo,hi⟩ := exists_between (lt_sub_iff_add_lt'.mpr gap)
  exact (survey γ' (pos.trans lo) (lt_sub_iff_add_lt'.mp hi)).frequent lo

end CutOverlaps.Dictionary.Similarity
