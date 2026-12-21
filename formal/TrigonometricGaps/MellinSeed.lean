import TrigonometricGaps.MellinIntegral
import TrigonometricGaps.MellinPhase
import TrigonometricGaps.Strip

/-!
A contour-free proof of the positive integral identity for a symmetric
spectrum. Integer values of the shifted variable are handled directly
by the factor 1 - cos(2πw).
-/

noncomputable section
open MeasureTheory Set Real
open TrigonometricGaps.Exchange

namespace TrigonometricGaps.Mellin

variable {B : Finset ℝ} {t v : ℝ} {k : ℕ}

theorem Symmetric.single_formula (hB : Symmetric B) {s : ℝ} (hs : s ∈ B)
    (hv : 0 < v) (hv' : v < 1) :
    Integrable (single s v) ∧
      pair s v = ((2 * sin (π*v) ^ 2 : ℝ) : ℂ) * ∫ u, single s v u := by
  have hθ : |s-π| < π := by
    obtain ⟨hp,hl⟩ := hB.bounds s hs
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  refine ⟨pole_integrable hv hv' hθ, ?_⟩
  rw [pair_formula s hv hv']
  exact congrArg (fun z : ℂ => ((2 * sin (π*v)^2 : ℝ) : ℂ) * z)
    (pole_integral hv hv' hθ).symm

private theorem unit_strip (hB : Symmetric B) (hk : k < B.card)
    (hv : 0 < v) (hv' : v < 1) :
    ((2 * sin (π*v)^2 : ℝ) : ℂ) *
      ((∫ u, ratio B u * exp (((k : ℝ)+v)*u) : ℝ) : ℂ) =
      ∑ s ∈ B, coeff B s * pair s ((k : ℝ)+v) := by
  rw [← integral_complex_ofReal]
  simp_rw [hB.split hk]
  have hi (s : ℝ) (hs : s ∈ B) :
      Integrable (fun u => coeff B s * root s ^ k * single s v u) :=
    (hB.single_formula hs hv hv').1.const_mul _
  rw [integral_finset_sum B hi, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro s hs
  rw [Exchange.pull, pair_nat_add, (hB.single_formula hs hv hv').2]
  ring

theorem Symmetric.seed_eq (hB : Symmetric B) (ht : t ∈ Ioo (-half B) (half B)) :
    seed B t = ((1 + sign B * cos (2*π*t) : ℝ) : ℂ) * (moment B t : ℂ) := by
  rw [mask, hB.moment_eq, seed]
  obtain ⟨hp,hm⟩ := inside ht
  let k := ⌊t + half B⌋₊
  let v := t + half B - k
  have he : t + half B = (k : ℝ) + v := by unfold v; ring
  have hk : k < B.card := (Nat.floor_lt hp.le).mpr hm
  have hv : 0 ≤ v := sub_nonneg.mpr (Nat.floor_le hp.le)
  have hv' : v < 1 := sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one _)
  rw [he, mask_nat_add]
  rcases eq_or_lt_of_le hv with h | h
  · rw [← h]
    simp
  · exact (unit_strip hB hk h hv').symm

theorem Symmetric.realizes (hB : Symmetric B) :
    Realizes (law B) (half B) (2*π) (sign B) B False := by
  refine ⟨fun _ => 1, ready_one (fun _ hx => hB.has_moments hx) _,
    dominates_one _, seed B, hB.band, ?_⟩
  intro t ht
  rw [mix_one, hB.seed_eq ht]
  rfl

private theorem seed_open (hB : Symmetric B) (ht : t ∈ Ioo (-half B) (half B)) :
    (seed B t).re = 2 * sin (π*(t + half B)) ^ 2 * moment B t := by
  rw [hB.seed_eq ht, mask, ← Complex.ofReal_mul, Complex.ofReal_re]

theorem Symmetric.seed_nonneg (hB : Symmetric B) (ht : t ∈ Icc (-half B) (half B)) :
    0 ≤ (seed B t).re := by
  have hs : Ioo (-half B) (half B) ⊆ {u | 0 ≤ (seed B u).re} := by
    intro u hu
    change 0 ≤ (seed B u).re
    rw [seed_open hB hu]
    exact mul_nonneg (by positivity) (hB.moment_pos hu).le
  have hc := closure_minimal hs (isClosed_le continuous_const
    (Complex.continuous_re.comp hB.band.continuous))
  rw [closure_Ioo (show -half B ≠ half B by linarith [hB.half_pos])] at hc
  exact hc ht

theorem Symmetric.seed_node (hB : Symmetric B) (ht : t ∈ Icc (-half B) (half B))
    (hz : (seed B t).re = 0) :
    ∃ l : Fin (B.card+1), t = (l.val : ℝ) - half B := by
  rcases ht.1.eq_or_lt with he|hl
  · exact ⟨0, by simpa using he.symm⟩
  rcases ht.2.eq_or_lt with he|hr
  · exact ⟨Fin.last _, by rw [he, Fin.val_last, half]; ring⟩
  have hi : t ∈ Ioo (-half B) (half B) := ⟨hl,hr⟩
  rw [seed_open hB hi] at hz
  have hs : sin (π*(t+half B)) = 0 := by
    by_contra hn
    exact (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) (sq_pos_of_ne_zero hn))
      (hB.moment_pos hi)).ne' hz
  obtain ⟨n,hn⟩ := Real.sin_eq_zero_iff.mp hs
  rw [mul_comm π] at hn
  have he := mul_right_cancel₀ pi_pos.ne' hn
  obtain ⟨hp,hm⟩ := inside hi
  have hn₀ : 0 ≤ n := by exact_mod_cast (show 0 ≤ (n : ℝ) by linarith)
  have he' : (n.toNat : ℝ) = t + half B := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hn₀, he]
  have hn₁ : n.toNat < B.card := by exact_mod_cast (he'.trans_lt hm)
  exact ⟨⟨n.toNat,by omega⟩, by dsimp; linarith⟩

end TrigonometricGaps.Mellin
