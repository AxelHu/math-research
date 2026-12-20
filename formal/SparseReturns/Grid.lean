import SparseReturns.TwoResolution
import SparseReturns.Adaptive

/-!
# Passing from a frequency to its reduced grid

The event is defined at the original integer frequency. Only nearby
rational points of bounded order are removed.
-/

open Real MeasureTheory TwoStrips FibreEntropy

namespace SparseReturns
noncomputable section

variable {a : ℤ} {b d k L : ℕ} {x T η : ℝ}

def gridNear (T : ℝ) (k : ℕ) : Set ℝ :=
  {x | ∃ a : ℤ, |k*x-a| ≤ exp (-5*exp T)}

def awaySmall (T : ℝ) (k b : ℕ) : Set ℝ :=
  gridNear T k \ ⋃ d : {d : ℕ // 0 < d ∧ d < 2^b}, gridNear T d.val

theorem reduce_grid (hk : 0 < k) (h : |k*x-a| ≤ exp (-5*exp T)) :
    ∃ (d : ℕ) (z : ℤ), 0 < d ∧ d ∣ k ∧ d.Coprime z.natAbs ∧
      |d*x-z| ≤ exp (-5*exp T) := by
  let g := k.gcd a.natAbs
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hk
  have hgk : g ∣ k := Nat.gcd_dvd_left _ _
  have hga : (g:ℤ) ∣ a := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_right _ _)
  let d := k/g
  let z := a/(g:ℤ)
  have hgp : 1 ≤ (g:ℝ) := by exact_mod_cast hg
  have hd : 0 < d := Nat.div_pos (Nat.le_of_dvd hk hgk) hg
  have hc : d.Coprime z.natAbs := by
    rw [show z = a/(g:ℤ) from rfl, Int.natAbs_ediv_of_dvd hga, Int.natAbs_natCast]
    exact Nat.coprime_div_gcd_div_gcd hg
  refine ⟨d,z,hd,Nat.div_dvd_of_dvd hgk,hc,?_⟩
  have hk' : (d:ℝ)*g = k := by exact_mod_cast Nat.div_mul_cancel hgk
  have ha' : (z:ℝ)*g = a := by exact_mod_cast Int.ediv_mul_cancel hga
  have he : |d*x-z| * g = |k*x-a| := by
    rw [← abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) g), ← abs_mul, sub_mul, ha',
      mul_right_comm, hk']
  exact (le_mul_of_one_le_right (abs_nonneg _) hgp).trans (he.le.trans h)

theorem awaySmall_subset (hk : 0 < k) (hc : k.Coprime 6)
    (hL : 4*k ≤ L)
    (h : ∀ d : ℕ, d ∣ k → 2^b ≤ d → ∀ y : ℝ, Exact d y →
      ∃ N, exp (η*log d) ≤ (orbit y N).card) :
    awaySmall T k b ⊆ fastOrbitApproximation T η L b := by
  rintro x ⟨⟨a,ha⟩,hsmall⟩
  obtain ⟨d,z,hd,hdk,hz,hx⟩ := reduce_grid hk ha
  have hdb : 2^b ≤ d := by
    by_contra! hu
    exact hsmall (Set.mem_iUnion.mpr ⟨⟨d,hd,hu⟩,z,hx⟩)
  refine ⟨d,z,hc.of_dvd_left hdk,hz,hdb,
    (Nat.mul_le_mul_left 4 (Nat.le_of_dvd hk hdk)).trans hL,
    h d hdk hdb _ (exact_signed_fraction hd hz),?_⟩
  have hp : 0 < (d:ℝ) := by positivity
  rw [← abs_of_nonneg hp.le, ← abs_mul, abs_of_pos hp, mul_sub, mul_div_cancel₀ _ hp.ne']
  exact hx

theorem integer_grid {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h₂ : Invariant μ 2) (h₃ : Invariant μ 3)
    (hT : 100 ≤ T) (he : 0 < η) (hb : 16 ≤ b*η)
    (hfit : 8*T < η*side T)
    (hk : 0 < k) (hc : k.Coprime 6) (hL : 4*k ≤ L)
    (h : ∀ d : ℕ, d ∣ k → 2^b ≤ d → ∀ y : ℝ, Exact d y →
      ∃ N, exp (η*log d) ≤ (orbit y N).card) :
    μ.real (awaySmall T k b) ≤
      gridEntropy μ L / (T - log 8) + 64 * gridEntropy μ (2^b) / (b*η) :=
  (measureReal_mono (awaySmall_subset hk hc hL h)).trans
    (two_resolution h₂ h₃ hT he hb hfit (by omega))

end
end SparseReturns
