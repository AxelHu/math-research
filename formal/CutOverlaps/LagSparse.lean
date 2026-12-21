import CutOverlaps.LagEstimate

/-! Exchange the two small parameters in the right order.
A fixed accuracy first sets the transfer cost and then a
single level-budget fraction for every sample size. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Lags

universe u v

theorem fees {C ε D : ℝ} (pos : 0 < C) (fee : 0 < ε) (large : 1 ≤ D) (K : ℕ) :
    ∃ η L : ℝ, 0 < η ∧ 0 < L ∧ ∀ a N M : ℝ, N ≤ C*M → a ≤ η*N →
      a*L + (D/L*(M+N*((K:ℝ)+1)) + M*(ε/3)) ≤ ε*M := by
  have pd := zero_lt_one.trans_le large
  let L := 3*D*(1+C*((K:ℝ)+1))/ε
  have pl : 0 < L := by unfold L; positivity
  let η := ε/(3*L*C)
  have hp : 0 < η := by unfold η; positivity
  refine ⟨η,L,hp,pl,?_⟩
  intro a N M bound few
  have one : a*L ≤ ε/3*M := by
    refine (mul_le_mul_of_nonneg_right
      (few.trans (mul_le_mul_of_nonneg_left bound hp.le)) pl.le).trans_eq ?_
    unfold η
    field_simp
  have two : D/L*(M+N*((K:ℝ)+1)) ≤ ε/3*M := by
    have cmp := add_le_add (le_refl M) (mul_le_mul_of_nonneg_right bound
      (by positivity : 0 ≤ (K:ℝ)+1))
    refine (mul_le_mul_of_nonneg_left cmp (div_nonneg pd.le pl.le)).trans_eq ?_
    unfold L
    field_simp
  linarith only [one,two]

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Finite A]

theorem sparse (p : Process A) {C ε : ℝ} (pos : 0 < C) (fee : 0 < ε) (K : ℕ) :
    ∃ η : ℝ, 0 < η ∧ ∀ {Ω : Type u} {X : Type v} [Fintype Ω] [MeasurableSpace X],
      ∀ {N n m : ℕ}, 0 < n → (N:ℝ) ≤ C*((m:ℝ)*n) →
      ∀ b : Profile A n, ∀ {τ : A → ℝ}, Pace τ K → ∀ q : Schedule Ω N n m,
      ∀ e : Experiment p Ω X, q.cost e ≤ η*N →
        q.score e τ b ≤ ε*((m:ℝ)*n) := by
  obtain ⟨D,high,h⟩ := estimate p (show 0 < ε/3 by positivity)
  obtain ⟨η,L,positive,pl,cost⟩ := fees pos fee high K
  refine ⟨η,positive,?_⟩
  intro Ω X inst space N n m pn size b τ pace q e few
  refine (h pn b pace q e L pl).trans ?_
  refine le_trans ?_ (cost _ _ _ size few)
  exact le_of_eq (by ring)

end CutOverlaps.Lags
