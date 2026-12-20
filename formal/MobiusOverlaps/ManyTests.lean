import MobiusOverlaps.ManyTargets

/-! Polynomial applications need an exponential lower bound after
a successful continuation. This quantitative version accepts a
different real test and normalization for each index. The common
word may be extended by any number of letters. -/

noncomputable section
open MeasureTheory Filter Topology Set
namespace MobiusOverlaps.Cuts.Process

universe v

theorem test_exponent {σ c : ℝ} (s₀ : 0 < σ) (s₁ : σ ≤ 1)
    (c₀ : 0 < c) (c₁ : c ≤ 1) (a L : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ (N : ℕ), 0 < N → ∀ i < 2*(L*N),
      (1/2 : ℝ)^(C*N) ≤ c * σ^(4*(a*i)) := by
  have t := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2 : ℝ))
    (by norm_num) (by norm_num)
  obtain ⟨C,hC,small⟩ := ((eventually_gt_atTop 0).and (t.eventually
    (gt_mem_nhds (by positivity : 0 < c*σ^(4*(a*(2*L))))))).exists
  refine ⟨C,hC,?_⟩
  intro N hN i hi
  rw [pow_mul]
  refine (pow_le_pow_left₀ (by positivity) (le_of_lt small) N).trans ?_
  rw [mul_pow,←pow_mul]
  refine mul_le_mul (pow_le_of_le_one c₀.le c₁ hN.ne') ?_ (by positivity) c₀.le
  apply pow_le_pow_of_le_one s₀.le s₁
  rw [mul_assoc 4 _ N,mul_assoc a _ N,mul_assoc 2 L N]
  exact Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left a hi.le)

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
  [Fintype A] [Nonempty A] (p : Process A)

theorem simultaneous_tests (hp : p.Positive) (a : ℕ) {d σ c : ℝ}
    (hd : 0 ≤ d) (s₀ : 0 < σ) (s₁ : σ ≤ 1) (c₀ : 0 < c) (c₁ : c ≤ 1) :
    ∃ L C : ℕ, 0 < L ∧ 0 < C ∧ ∀ N : ℕ, 0 < N → ∀ M : ℕ,
      ∀ (J : Type v) [Fintype J], (Fintype.card J : ℝ) ≤ d^N →
      ∀ (F : J → Word A (a * (2*(L*N)) + M) → ℝ) (B : J → ℝ), (∀ j, 0 ≤ B j) →
      (∀ j i, i < 2*(L*N) → ∀ u : Word A (a*i), ∃ w : Word A a,
        ∀ x ∈ cylinder 0 u ∩ cylinder (a*i) w,
          c * σ^(4*(a*i)) * B j ≤ |F j (block 0 (a * (2*(L*N)) + M) x)|) →
      1/2 ≤ p.law.real {x | ∀ j, (1/2 : ℝ)^(C*N) * B j ≤
        |F j (block 0 (a * (2*(L*N)) + M) x)|} := by
  obtain ⟨L,hL,h⟩ := p.many_targets hp a hd
  obtain ⟨C,hC,bound⟩ := test_exponent s₀ s₁ c₀ c₁ a L
  refine ⟨L,C,hL,hC,?_⟩
  intro N hN M J _ size F B hb success
  let E (j : J) := {x : Path A | (1/2:ℝ)^(C*N) * B j ≤
      |F j (block 0 (a * (2*(L*N)) + M) x)|}
  have target (j : J) (i : ℕ) (hi : i < 2*(L*N)) (u : Word A (a*i)) :
      ∃ w : Word A a, cylinder 0 u ∩ cylinder (a*i) w ⊆ E j := by
    obtain ⟨w,hw⟩ := success j i hi u
    exact ⟨w,fun x hx => (mul_le_mul_of_nonneg_right (bound N hN i hi) (hb j)).trans
      (hw x hx)⟩
  exact (h N hN J size E target).trans (measureReal_mono (fun _ hx => mem_iInter.mp hx))

end MobiusOverlaps.Cuts.Process
