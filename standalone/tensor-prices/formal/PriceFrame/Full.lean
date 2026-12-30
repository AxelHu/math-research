module
public import PriceFrame.Bases

@[expose] public section

/-!
# The global comparison in the original coordinates

Assign all unused slots to a single level c. In the intended application
c is last, but that order assumption is unnecessary because the rank
term always includes the entire prefix through each active level.
-/

namespace PhasePrices.Frame

noncomputable section
open Finset Module Submodule

open PhasePrices.Transfer
open scoped BigOperators

variable {I : Type} {J W : Type*} [LinearOrder I] [Fintype I] [LinearOrder J]
    (t : I → J) (c : J)

def extra (r : (↥(band t c) → W) → ℂ) (j : J) (z : ↥(band t j) → W) :=
  if h : j = c then r (h ▸ z) else 1

omit [LinearOrder I] in
lemma extra_at (r : (↥(band t c) → W) → ℂ) (z : ↥(band t c) → W) :
    extra t c r c z = r z := by simp [extra]

variable [Fintype J]

omit [LinearOrder I] in
lemma extra_bound (r : (↥(band t c) → W) → ℂ) (hr : ∀ z, ‖r z‖ ≤ 1) :
    ∀ j ∉ univ.erase c, ∀ z, ‖extra t c r j z‖ ≤ 1 := by
  intro j hj
  have he : j = c := by simpa using hj
  subst j
  simpa only [extra_at] using hr

omit [LinearOrder I] in
lemma prod_value (a : I → W → ℂ) (r : (↥(band t c) → W) → ℂ) (z : I → W) :
    ∏ j, value t (univ.erase c) a (extra t c r) z j =
      r (fun i => z i.val) * ∏ i with t i ≠ c, a i (z i) := by
  rw [← mul_prod_erase _ _ (mem_univ c)]
  have he : value t (univ.erase c) a (extra t c r) z c = r (fun i => z i.val) := by
    rw [value, ite_eq_right (notMem_erase _ _), extra_at]
  rw [he]
  congr 1
  refine (prod_congr rfl (g := fun j => ∏ i ∈ band t j, a i (z i))
    (fun j hj => ite_eq_left hj)).trans ?_
  simpa only [band, mem_erase, mem_univ, and_true] using
    prod_fiberwise_eq_prod_filter univ (univ.erase c) t (fun i => a i (z i))

variable {F : Type} [Field F] [Fintype F] [AddCommGroup W] [Fintype W] [Module F W]

/-- Direct end-to-end comparison. The two bases, levels, unit factors,
and arbitrary bounded functions on the unused band are the input data.
No quotient, information-set, character-coordinate or interpolation
hypotheses are required. -/
theorem full_transfer (U V : (Matrix I I F)ˣ) (a b : I → W → ℂ)
    (r s : (↥(band t c) → W) → ℂ)
    (hr : ∀ z, ‖r z‖ ≤ 1) (hs : ∀ z, ‖s z‖ ≤ 1)
    (ε : J → ℝ) (h0 : ∀ j, 0 ≤ ε j) (h1 : ∀ j, Real.exp 1 * (2 * ε j) ≤ 1)
    (ha : ∀ i, t i ≠ c → Close (a i) (ε (t i)))
    (hb : ∀ i, t i ≠ c → Close (b i) (ε (t i)))
    {d : ℕ} (hd : Fintype.card W ≤ 2 ^ d) :
    ‖𝔼 z : I → W, r (fun i => evaluate U.val z i.val) * s (fun i => evaluate V.val z i.val) *
        ∏ i with t i ≠ c, a i (evaluate U.val z i) * b i (evaluate V.val z i)‖ ≤
      Real.exp (4 * slope W d *
        (∑ j ∈ univ.erase c, (rows (V.val - U.val) (through t j)).rank * ε j ^ 2) -
        costRate / 4 * ∑ i with t i ≠ c, deficit (a i) (b i)) := by
  have h := two_bases U V t (univ.erase c) a b (extra t c r) (extra t c s)
    (extra_bound t c r hr) (extra_bound t c s hs) ε h0 h1
    (fun i hi => ha i (mem_erase.mp hi).1) (fun i hi => hb i (mem_erase.mp hi).1) hd
  have he (z : I → W) :
      ∏ j, value t (univ.erase c) a (extra t c r) (evaluate U.val z) j *
        value t (univ.erase c) b (extra t c s) (evaluate V.val z) j =
        r (fun i => evaluate U.val z i.val) * s (fun i => evaluate V.val z i.val) *
          ∏ i with t i ≠ c, a i (evaluate U.val z i) * b i (evaluate V.val z i) := by
    rw [prod_mul_distrib, prod_value, prod_value, prod_mul_distrib, mul_mul_mul_comm]
  simp only [he, sum_sub_distrib, mul_assoc, ← mul_sum] at h
  have hf : ∑ j ∈ univ.erase c, ∑ i ∈ band t j, deficit (a i) (b i) =
      ∑ i with t i ≠ c, deficit (a i) (b i) := by
    simpa only [band, mem_erase, mem_univ, and_true] using
      sum_fiberwise_eq_sum_filter univ (univ.erase c) t (fun i => deficit (a i) (b i))
  rw [hf] at h
  simpa only [mul_assoc] using h

end
end PhasePrices.Frame
