import Mathlib.Analysis.Subadditive
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Lattice.Fold

/-! A common asymptotic rate from the maximal sequence on a finite orbit. -/

open Filter Topology

namespace CompactOrbit

/-- Only comparisons in which the first state attains the maximum are needed.
The maximizing state may vary with the word length. -/
theorem finite_orbit_rate {X : Type*} (s : Finset X) (hs : s.Nonempty) (A : X → ℕ → ℝ)
    (h0 : ∀ x ∈ s, ∀ n, 0 ≤ A x n)
    (hsub : ∀ n m, s.sup' hs (fun x => A x (n+m)) ≤
      s.sup' hs (fun x => A x n) + s.sup' hs (fun x => A x m))
    (hosc : ∀ x ∈ s, ∀ y ∈ s, ∃ C : ℝ, ∀ n,
      A x n = s.sup' hs (fun z => A z n) → A x n - A y n ≤ C)
    (χ : ℝ) (hχ : 0 < χ) :
    ∃ r : ℝ, ∀ x ∈ s, Tendsto (fun n => A x n / (n * χ)) atTop (𝓝 r) := by
  classical
  let M (n : ℕ) := s.sup' hs (fun x => A x n)
  have hM : Subadditive M := hsub
  have hle (x : X) (hx : x ∈ s) (n : ℕ) : A x n ≤ M n :=
    Finset.le_sup' (fun z => A z n) hx
  have hb : BddBelow (Set.range fun n => M n / n) := by
    obtain ⟨x, hx⟩ := hs
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact div_nonneg ((h0 x hx n).trans (hle x hx n)) (Nat.cast_nonneg n)
  have hlim := hM.tendsto_lim hb
  refine ⟨hM.lim / χ, ?_⟩
  intro y hy
  let cost (x : X) := if hx : x ∈ s then (hosc x hx y hy).choose else 0
  let C := s.sup' hs cost
  have hgap (n : ℕ) : M n - C ≤ A y n := by
    obtain ⟨x, hx, he⟩ := s.exists_mem_eq_sup' hs (fun z => A z n)
    have hc : A x n - A y n ≤ cost x := by
      simp only [cost, dif_pos hx]
      exact (hosc x hx y hy).choose_spec n he.symm
    apply sub_le_comm.mp
    rw [show M n = A x n from he]
    exact hc.trans (Finset.le_sup' cost hx)
  have hlo := hlim.sub (tendsto_const_div_atTop_nhds_zero_nat C)
  rw [sub_zero] at hlo
  have hy' : Tendsto (fun n => A y n / n) atTop (𝓝 hM.lim) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hlim
    · intro n
      change M n / n - C / n ≤ A y n / n
      rw [← sub_div]
      exact div_le_div_of_nonneg_right (hgap n) (Nat.cast_nonneg n)
    · exact fun n => div_le_div_of_nonneg_right (hle y hy n) (Nat.cast_nonneg n)
  simp only [div_mul_eq_div_div]
  exact hy'.div (tendsto_const_nhds (x := χ)) hχ.ne'

end CompactOrbit
