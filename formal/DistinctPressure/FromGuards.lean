import DistinctPressure.RowBridge
import DistinctPressure.DefectDimension

/-!
# From guarded tests to the dimension of a real compact set

The local information estimates and the existence of the tests at the
stated parameters remain inputs. The pressure target, the collision and
tail costs, the choice of a short gap, and the final descent are derived.
-/

noncomputable section
namespace DistinctPressure.Scale

open Defect Pressure Pressure.Interval
open scoped ENNReal

variable {α ι : Type*} [Monoid α] {S : System α}
    {D b : ℝ} {pack : ι → Packet} {p : ℕ → α → ℝ}

/-- For each finite number of middle tests, realize them on a common
packet. The metric describes the actual target after the common inner
composition. Its minimum gap does not enter the choice of constants. -/
def HasRows (S : System α) (D b : ℝ) (pack : ι → Packet) (p : ℕ → α → ℝ) : Prop :=
  ∀ θ : ℝ, 0 < θ → θ < 1/2 → ∀ i : ι, ∀ J : ℕ, 0 < J →
    ∀ ζ : ℝ, 0 < ζ → ζ < 1/20 →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ, 0 < τ → ∀ N : ℕ,
      ∃ (n : ℕ) (j : ι) (A : ℝ → ℝ) (x : ℕ → Reading),
        N ≤ n ∧ (pack j).slots = (pack i).copies b n * (pack i).slots ∧
        (∀ k < J, (x k).error ≤ τ * n) ∧
        ∃ _ : MetricSpace (Support S n),
          Trials S (p n) (pack i) (pack j) n ((pack i).copies b n) J D θ ζ C A x

theorem HasRows.toScales (rows : HasRows S D b pack p)
    (ht : ∀ n, S.Target n (p n)) : HasScales S D b pack p := by
  intro θ hθ hθ' i J hJ
  obtain ⟨s, q, ζ, hm⟩ := exists_margins hθ
  obtain ⟨C, hC, tests⟩ := rows θ hθ hθ' i J hJ ζ hm.2.2.2.2.1 hm.2.2.2.2.2.1
  refine ⟨2*C, ?_⟩
  intro τ hτ N
  obtain ⟨n, j, A, x, hn, hslot, herr, d, hrow⟩ :=
    tests τ hτ (max (max N 1) ⌈(2 / Real.log 2) / τ⌉₊)
  letI := d
  have hn' : 0 < n := by omega
  have hlim : ⌈(2 / Real.log 2) / τ⌉₊ ≤ n := by omega
  have hs := (div_le_iff₀ hτ).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr hlim))
  refine ⟨n, j, A, _, x, _, 1, by omega, hslot,
    hrow.scales (ht n) hn' hθ hθ' hm hC, herr, ?_⟩
  rw [mul_one, mul_comm τ]
  exact (small_total n).trans hs

variable {σ : Type*} [Fintype σ] [Nonempty σ] [Nonempty ι]
    (G : Generators σ) (K : Set unitInterval)

/-- Conditional on the local tests and information bound, with the
pressure defined by the distinct restrictions to the unit interval. -/
theorem dimension_of_guards
    (hinv : ∀ z : unitInterval, z ∈ K ↔ ∃ i, ∃ x ∈ K, G.restrict i x = z)
    {s : ℝ} (hs : 0 ≤ s) (hz : ZeroPressure G s)
    (htest :
      let D := (dimH K).toReal
      let S := G.family.system
      D < 1 → SingleRead S D (S.law D) ∨
        ∃ b > 0, (∀ i, (pack i).information ≤ D * (pack i).lyapunov) ∧
          HasRows S D b pack (S.law D)) :
    dimH ((Subtype.val : unitInterval → ℝ) '' K) = ENNReal.ofReal (min 1 s) := by
  apply dimension_of_packet_inputs G K (pack := pack) hinv hs hz
  intro hD
  rcases htest hD with h | ⟨b, hb, hinfo, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨b, hb, hinfo, h.toScales
      (G.family.system.law_admissible ENNReal.toReal_nonneg hD.le)⟩

end DistinctPressure.Scale
