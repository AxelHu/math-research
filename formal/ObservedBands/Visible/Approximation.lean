import ObservedBands.Visible.Nearest

/-! Uniform approximation of an arbitrary complex amplitude on a
compact set by values chosen only on that set. -/

noncomputable section
namespace Visible
open Real Finset Set

variable {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Fintype ι] [DecidableEq ι] {N : ℕ} {τ Q L : ℝ} {K : Set V}

def approx (b : OrthonormalBasis ι ℝ V) (τ : ℝ) (y : (ι → Fin N) → V)
    (f : V → ℂ) (x : V) :=
  ∑ k : ι → Fin N, f (y k)*(density (sample b τ x) k : ℂ)

def meshError (d N : ℕ) (τ : ℝ) := Real.sqrt ((d:ℝ) / ((N:ℝ)*τ^2))

theorem partition_error (b : OrthonormalBasis ι ℝ V) (hN : 0<N) (τ : ℝ)
    {f : V → ℂ} (hl : ∀ x∈K, ∀ y∈K, ‖f x-f y‖≤L*‖x-y‖)
    {y : (ι → Fin N) → V} (hy : ∀ k, y k∈K) (x : V) (hx : x∈K) :
    ‖f x-approx b τ y f x‖ ≤ L*∑ k, density (sample b τ x) k*‖x-y k‖ := by
  have h₁ : ∑ k : ι → Fin N, (density (sample b τ x) k : ℂ)=1 := by
    rw [←Complex.ofReal_sum,density_one hN (sample_unit b τ x),Complex.ofReal_one]
  have h₂ : f x-approx b τ y f x =
       ∑ k : ι → Fin N, (f x-f (y k))*(density (sample b τ x) k : ℂ) := by
    simp_rw [sub_mul]
    rw [sum_sub_distrib,←mul_sum,h₁,mul_one,approx]
  rw [h₂,mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (density_nonnegative _ _)]
  exact (mul_le_mul_of_nonneg_right (hl x hx _ (hy k)) (density_nonnegative _ _)).trans_eq
    (by ring)

theorem approximation (b : OrthonormalBasis ι ℝ V) (hN : 0<N) (ht : 0<τ)
    (hQ : 4*τ*Q≤1) (hc : IsCompact K) (he : K.Nonempty) (hb : ∀ x∈K, ‖x‖≤Q) :
    ∃ y : (ι → Fin N) → V, (∀ k, y k∈K) ∧
      ∀ (f : V → ℂ) (L : ℝ), 0≤L → (∀ x∈K, ∀ w∈K, ‖f x-f w‖≤L*‖x-w‖) →
      ∀ x∈K, ‖f x-approx b τ y f x‖ ≤ L*meshError (Fintype.card ι) N τ := by
  choose y hy hm using fun k : ι → Fin N => nearest b ht hQ hc he hb k
  refine ⟨y,hy,fun f L hL hl x hx => ?_⟩
  exact (partition_error b hN τ hl hy x hx).trans
    (mul_le_mul_of_nonneg_left (distance_average b ht hN x y (fun k => hm k x hx)) hL)

end Visible
