import SparseReturns.Grid

/-!
# A single return exponent for the prime support

A fixed B with every prime divisor of k dividing 2^B - 1 suffices.
The exponents in k have no upper bound.
-/

open Real MeasureTheory FibreEntropy

namespace SparseReturns
noncomputable section

variable {B b d k L : ℕ} {y T : ℝ}

theorem long_orbit (data : StepData d (2^B)) (hy : Exact d y) :
    ∃ N, d / core d (2^B) ≤ (orbit y N).card := by
  let b := d / core d (2^B)
  let M := b*B+1
  have hi : b*B < M := by omega
  have hj : b*0 < M := by simp [M]
  have hdata : StepData d (2^B*3^0) := by simpa using data
  have hb : core d (2^B*3^0)*b ≤ d := by
    simpa only [pow_zero, mul_one, b] using Nat.mul_div_le d (core d (2^B))
  have hinj := rep_injective hdata (dvd_refl d) hy hi hj hb
  let v : Fin b → ↥(orbit y M) := fun s => ⟨value y (rep hi hj s),
    Finset.mem_image.mpr ⟨rep hi hj s,Finset.mem_univ _,rfl⟩⟩
  have hv : Function.Injective v := fun _ _ h => hinj (congrArg Subtype.val h)
  refine ⟨M,?_⟩
  simpa [b] using Fintype.card_le_of_injective v hv

theorem root_bound (hd : 0 < d) (hh : (2^B)^2 ≤ d) (data : StepData d (2^B)) :
    exp (1/2*log d) ≤ ((d / core d (2^B) : ℕ) : ℝ) := by
  let f := core d (2^B)
  let r := d/f
  have hfg : f ≤ 2^B := by
    apply le_trans (Nat.gcd_le_right _ (Nat.sub_pos_of_lt data.act))
    exact Nat.sub_le _ _
  have hff : f*f ≤ d := by
    rw [sq] at hh
    exact (Nat.mul_le_mul hfg hfg).trans hh
  have hfr : f*r = d := Nat.mul_div_cancel' (core_dvd _ _)
  have h₁ : f ≤ r :=
    Nat.le_of_mul_le_mul_left (hff.trans hfr.ge) data.core_pos
  have h₂ : d ≤ r^2 := by
    rw [sq]
    exact hfr.ge.trans (Nat.mul_le_mul_right _ h₁)
  have hp : 0 < (d:ℝ) := by positivity
  have hl : (exp (1/2*log d))^2 = d := by
    rw [sq, ← exp_add, show 1/2*log d + 1/2*log d = log d by ring, exp_log hp]
  have hr : (d:ℝ) ≤ (r:ℝ)^2 := by exact_mod_cast h₂
  change exp (1/2*log d) ≤ (r:ℝ)
  nlinarith [Nat.cast_nonneg (α:=ℝ) r]

theorem common_exponent (hB : 0 < B) (hb : B*2 ≤ b)
    (hk : 0 < k) (hc : k.Coprime 6)
    (hp : ∀ p ∈ k.primeFactors, p ∣ 2^B-1)
    (hdk : d ∣ k) (hdb : 2^b ≤ d) (hy : Exact d y) :
    ∃ N, exp (1/2 * log d) ≤ (orbit y N).card := by
  have hd := Nat.pos_of_dvd_of_pos hdk hk
  have hdata : StepData d (2^B) := by
    refine ⟨hd,hc.of_dvd_left hdk,one_lt_pow₀ (by decide) hB.ne',?_⟩
    intro p hpd
    have h := Nat.mem_primeFactors.mp hpd
    exact hp p (Nat.mem_primeFactors.mpr ⟨h.1,dvd_trans h.2.1 hdk,hk.ne'⟩)
  have hh : (2^B)^2 ≤ d := by
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by decide) hb).trans hdb
  obtain ⟨N,hN⟩ := long_orbit hdata hy
  exact ⟨N,(root_bound hd hh hdata).trans (Nat.cast_le.mpr hN)⟩

theorem fixed_support {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h₂ : Invariant μ 2) (h₃ : Invariant μ 3)
    (hT : 100 ≤ T) (hb : 32 ≤ b) (hfit : 16*T < side T)
    (hk : 0 < k) (hc : k.Coprime 6) (hL : 4*k ≤ L)
    (hB : 0 < B) (hbB : B*2 ≤ b)
    (hp : ∀ p ∈ k.primeFactors, p ∣ 2^B-1) :
    μ.real (awaySmall T k b) ≤
      gridEntropy μ L / (T - log 8) + 128 * gridEntropy μ (2^b) / b := by
  have hh : 16 ≤ b*(1/2:ℝ) := by
    have hb₀ : (32:ℝ) ≤ b := by exact_mod_cast hb
    linarith
  have ht := integer_grid h₂ h₃ hT (by norm_num) hh (by linarith) hk hc hL
    (fun _ hdk hdb _ hy => common_exponent hB hbB hk hc hp hdk hdb hy)
  refine ht.trans (le_of_eq ?_)
  congr 1
  ring

end
end SparseReturns
