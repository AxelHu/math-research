import CompactOrbit.OrbitReach
import CompactOrbit.PrefixEntropy
import CompactOrbit.FiniteRate

/-!
# The common entropy rate of a finite orbit of row spaces

The maximum at each length is subadditive. To control the oscillation it
suffices to retain one prefix in the difference between the maximum and
the average suffix entropy. No period or spectral assumption is used.
-/

noncomputable section
open Filter Topology
namespace CompactOrbit.Blocks

variable {I E : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] (b : Blocks I E)

/-- The entropy deficit along one specified prefix can be charged to
its initial entropy and the difference from the upper bound. -/
theorem transition_bound (P : Submodule ℝ E) (m n : ℕ)
    (u : LetterWord I m) (M : ℝ)
    (hmax : ∀ v, b.readEntropy (pullRow (b.wordLinear m v) P) n ≤ M) :
    b.prob m u * (M - b.readEntropy (pullRow (b.wordLinear m u) P) n) ≤
      b.readEntropy P m + M - b.readEntropy P (n+m) := by
  let B := fun v => b.readEntropy (pullRow (b.wordLinear m v) P) n
  calc
    _ ≤ ∑ v, b.prob m v * (M - B v) :=
      Finset.single_le_sum
        (fun v _ => mul_nonneg (b.prob_pos _ v).le (sub_nonneg.mpr (hmax v)))
        (Finset.mem_univ u)
    _ = M - ∑ v, b.prob m v * B v := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, b.prob_sum, one_mul]
    _ ≤ _ := by
      have h := b.prefix_entropy_le P m n
      change b.readEntropy P (n+m) ≤ b.readEntropy P m + ∑ v, b.prob m v * B v at h
      linarith

theorem orbit_rate {Q : Submodule ℝ E} (hf : (b.rowOrbit Q).Finite)
    (χ : ℝ) (hχ : 0 < χ) :
    ∃ r : ℝ, ∀ P ∈ b.rowOrbit Q,
      Tendsto (fun n => b.readEntropy P n / (n * χ)) atTop (𝓝 r) := by
  let s := hf.toFinset
  have hs (P : Submodule ℝ E) : P ∈ s ↔ P ∈ b.rowOrbit Q := hf.mem_toFinset
  have hne : s.Nonempty := ⟨Q, (hs Q).mpr (b.rowOrbit_self Q)⟩
  let M := fun n => s.sup' hne (fun P => b.readEntropy P n)
  have le_max (P : Submodule ℝ E) (hp : P ∈ s) (n : ℕ) : b.readEntropy P n ≤ M n :=
    Finset.le_sup' (fun R => b.readEntropy R n) hp
  have pulled (P : Submodule ℝ E) (hp : P ∈ s) (n m : ℕ)
      (u : LetterWord I m) : b.readEntropy (pullRow (b.wordLinear m u) P) n ≤ M n :=
    le_max _ ((hs _).mpr (b.orbit_forward ((hs _).mp hp) m u)) n
  have hsub (n m : ℕ) : M (n+m) ≤ M n + M m := by
    apply Finset.sup'_le
    intro P hp
    refine (b.prefix_entropy_le P m n).trans ?_
    rw [add_comm (M n)]
    apply add_le_add (le_max P hp m)
    calc
      _ ≤ ∑ u, b.prob m u * M n := Finset.sum_le_sum fun u _ =>
        mul_le_mul_of_nonneg_left (pulled P hp n m u) (b.prob_pos m u).le
      _ = _ := by rw [← Finset.sum_mul, b.prob_sum, one_mul]
  have hosc : ∀ P ∈ s, ∀ R ∈ s, ∃ C : ℝ, ∀ n, b.readEntropy P n = M n →
      b.readEntropy P n - b.readEntropy R n ≤ C := by
    intro P hp R hr
    obtain ⟨m, u, hu⟩ := b.orbit_communicates hf ((hs _).mp hp) ((hs _).mp hr)
    refine ⟨b.readEntropy P m / b.prob m u, ?_⟩
    intro n he
    have hh := b.transition_bound P m n u (M n) (pulled P hp n m)
    rw [hu, ← he] at hh
    have hn : b.readEntropy P n ≤ b.readEntropy P (n+m) := by
      rw [Nat.add_comm]
      exact b.suffix_entropy_le P n m
    rw [le_div_iff₀ (b.prob_pos m u), mul_comm]
    exact hh.trans (by linarith)
  obtain ⟨r, hr⟩ := finite_orbit_rate s hne b.readEntropy
    (fun P _ => b.readEntropy_nonneg P) hsub hosc χ hχ
  exact ⟨r, fun P hp => hr P ((hs P).mpr hp)⟩

end CompactOrbit.Blocks
