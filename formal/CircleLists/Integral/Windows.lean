import Mathlib.MeasureTheory.Integral.Average
import CircleLists.Integral.Multiplicity

/-! Integrated list bound on separated windows. The spectral data can be
chosen at individual frequencies, with no measurable choice of vectors. -/
noncomputable section
open MeasureTheory Finset
open scoped ComplexConjugate
namespace CircleLists.Integral

open scoped ENNReal Function

variable {J : Type*} [Fintype J]

omit [Fintype J] in
theorem cell_injective {r : J → ℝ} {m : J → ℕ}
    (hr : ∀ j, UnitCell (m j) (r j))
    (hs : ∀ i j, i ≠ j → 1 ≤ |r i - r j|) : Function.Injective m := by
  intro i j he
  by_contra hij
  have hi := hr i
  have hj := hr j
  rw [he] at hi
  have hlt : |r i - r j| < 1 :=
    abs_sub_lt_iff.mpr ⟨by linarith only [hi.2, hj.1], by linarith only [hj.2, hi.1]⟩
  exact (hs i j hij).not_gt hlt

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {P : ℝ → X × Y → ℂ} {V : X × Y → ℂ} {p : X × Y → ℕ → ℝ}
  {Ω : Measure ℝ} {E : J → Set ℝ} {F : ℝ → ℝ} {b n : ℕ} {u a W : ℝ}

/-- The input line norm is required only across different windows and
only at the integer-quotient band containing the frequency difference.
The width bound is a bound on the mass of a single window under Ω. -/
theorem spectral_windows
    (hb : 0 < b)
    (hE : ∀ j, MeasurableSet (E j))
    (h0 : ∀ j, Ω (E j) ≠ 0) (h1 : ∀ j, Ω (E j) ≠ ∞)
    (hw : ∀ j, Ω.real (E j) ≤ W) (hw' : 0 ≤ W)
    (hF : ∀ j, IntegrableOn F (E j) Ω)
    (hc : ∀ j t, t ∈ E j → 0 ≤ t + a ∧ t + a < (b : ℝ)^n)
    (hs : ∀ i j, i ≠ j → ∀ s ∈ E i, ∀ t ∈ E j, 1 ≤ |s - t|)
    (hm : μ.real Set.univ ≤ 1) (hn : ν.real Set.univ ≤ 1)
    (hP' : ∀ t, Measurable (P t)) (hP : ∀ t z, ‖P t z‖ = 1)
    (hV' : Measurable V) (hV : ∀ z, ‖V z‖ ≤ 1)
    (hcut : Cutoffs V p n) (hp : ∀ k ≤ n, Measurable (fun z => p z k))
    (hu : 0 ≤ u)
    (ht : ∀ i j, i ≠ j → ∀ s ∈ E i, ∀ t ∈ E j, ∀ k < n,
      (b : ℝ)^k ≤ |s - t| → |s - t| ≤ (b : ℝ)^(k+1) →
      LineBound μ ν (fun z => (p z (k+1) : ℂ) * (P s z * conj (P t z))) u)
    (hdata : ∀ j t, t ∈ E j → ∃ D : Witnesses μ ν (P t) V u, F t ≤ D.mass) :
    (∫ t in ⋃ j, E j, F t ∂Ω) ≤ W * ((3 : ℝ)^n * 8) := by
  classical
  have hdis : Pairwise (Disjoint on E) := by
    intro i j hij
    refine Set.disjoint_left.mpr fun t hi hj => ?_
    have h := hs i j hij t hi t hj
    norm_num at h
  choose r hr hr' using (fun j => exists_setAverage_le (h0 j) (h1 j) (hF j))
  choose D hD using (fun j => hdata j (r j) (hr j))
  let m (j : J) := ⌊r j + a⌋₊
  let x (j : J) := r j + a
  have hcell (j : J) : UnitCell (m j) (x j) :=
    ⟨Nat.floor_le (hc j _ (hr j)).1, Nat.lt_floor_add_one _⟩
  have hcap (j : J) : m j < b^n := by
    have h := (hcell j).1.trans_lt (hc j _ (hr j)).2
    exact_mod_cast h
  have he (i j : J) : x i - x j = r i - r j := by simp [x]
  have hinj := cell_injective hcell (fun i j hij => by
    rw [he]
    exact hs i j hij _ (hr i) _ (hr j))
  have htest : GapTests μ ν (P ∘ r) p x m b n u := by
    intro i j hij k hk
    rw [he]
    exact ht i j (ne_of_apply_ne m hij) _ (hr i) _ (hr j) k hk
  have hlist := mass_list hb hcap hcell hinj hm hn (fun j => hP' (r j))
    (fun j => hP (r j)) hV' hV hcut hp hu htest D
  rw [integral_iUnion_fintype hE hdis hF]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hlist hw')
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [← measure_smul_setAverage F (h1 j), smul_eq_mul]
  exact (mul_le_mul_of_nonneg_left ((hr' j).trans (hD j)) (measureReal_nonneg)).trans
    (mul_le_mul_of_nonneg_right (hw j) (D j).mass_nonneg)
end CircleLists.Integral
