import DistinctPressure.PressureProduct
import Mathlib.Analysis.Subadditive

/-! Pressure is computed from the norms of distinct products. At every
positive length the normalized weights attain at least the limiting
gain, with a uniform lower bound for every atom. -/

noncomputable section
namespace DistinctPressure.Pressure.System
open Finset Filter
open scoped Topology

variable {α : Type*} [Monoid α] (S : System α)

/-- The base-two pressure, defined by its positive-length infimum. -/
def pressure (s : ℝ) : ℝ :=
  sInf ((fun n : ℕ => bits (S.Z s n) / n) '' Set.Ici 1)

theorem bits_subadditive {s : ℝ} (hs : 0 ≤ s) :
    Subadditive (fun n => bits (S.Z s n)) := by
  intro m n
  exact (bits_le (S.Z_pos s (m+n)) (S.Z_submultiplicative hs m n)).trans_eq
    (bits_mul (S.Z_pos s m) (S.Z_pos s n))

theorem bits_lo_neg : bits S.lo < 0 :=
  div_neg_of_neg_of_pos (Real.log_neg S.lo_pos S.lo_lt) log_two_pos

theorem bits_hi_neg : bits S.hi < 0 :=
  div_neg_of_neg_of_pos (Real.log_neg S.hi_pos S.hi_lt) log_two_pos

theorem bits_Z_lower {s : ℝ} (hs : 0 ≤ s) (n : ℕ) :
    s * bits S.lo * n ≤ bits (S.Z s n) := by
  have h := bits_le (Real.rpow_pos_of_pos (pow_pos S.lo_pos n) s) (S.Z_lower hs n)
  rw [bits_rpow (pow_pos S.lo_pos n), bits_pow] at h
  convert h using 1
  ring

theorem bits_Z_upper {s : ℝ} (hs : 0 ≤ s) (n : ℕ) :
    bits (S.Z s n) ≤ n * bits S.letters.card := by
  exact (bits_le (S.Z_pos s n) (S.Z_le_card hs n)).trans_eq (bits_pow _ _)

theorem bounded_below {s : ℝ} (hs : 0 ≤ s) :
    BddBelow (Set.range fun n : ℕ => bits (S.Z s n) / n) := by
  refine ⟨s * bits S.lo, ?_⟩
  rintro _ ⟨n, rfl⟩
  by_cases h : n = 0
  · simp only [h, Nat.cast_zero, div_zero]
    exact mul_nonpos_of_nonneg_of_nonpos hs S.bits_lo_neg.le
  · exact (le_div_iff₀ (by positivity : (0 : ℝ) < n)).mpr (S.bits_Z_lower hs n)

theorem tendsto_pressure {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun n : ℕ => bits (S.Z s n) / n) atTop (𝓝 (S.pressure s)) := by
  have h := (S.bits_subadditive hs).tendsto_lim (S.bounded_below hs)
  rw [Subadditive.lim] at h
  exact h

theorem pressure_le_level {s : ℝ} (hs : 0 ≤ s) {n : ℕ} (hn : 0 < n) :
    S.pressure s * n ≤ bits (S.Z s n) := by
  have h := (S.bits_subadditive hs).lim_le_div (S.bounded_below hs) hn.ne'
  rw [Subadditive.lim] at h
  exact (le_div_iff₀ (by positivity : (0 : ℝ) < n)).mp h

theorem pressure_zero_nonneg : 0 ≤ S.pressure 0 := by
  refine ge_of_tendsto (S.tendsto_pressure le_rfl) ?_
  filter_upwards with n
  have h := S.bits_Z_lower (le_refl (0 : ℝ)) n
  simp only [zero_mul] at h
  exact div_nonneg h (Nat.cast_nonneg n)

/-- The exponent used for the lower bound on the atom masses. -/
def massExponent : ℝ := bits S.letters.card - bits S.lo

theorem massExponent_pos : 0 < S.massExponent := by
  have hc : (1 : ℝ) ≤ S.letters.card := by exact_mod_cast S.nonempty.card_pos
  have hb := bits_le zero_lt_one hc
  rw [bits_one] at hb
  exact sub_pos.mpr (S.bits_lo_neg.trans_le hb)

theorem gibbs_mass_lower {D : ℝ} (hD : 0 ≤ D) (hD1 : D ≤ 1)
    {n : ℕ} {x : α} (hx : x ∈ S.maps n) :
    (2 : ℝ) ^ (-(S.massExponent * n)) ≤ gibbs (S.maps n) S.scale D x := by
  have hw : ∀ x ∈ S.maps n, 0 < S.scale x := fun _ h => S.scale_pos h
  have hpos := gibbs_pos hw hx D
  have hsur := gibbs_surprise hw hx D
  have hscale := bits_le (pow_pos S.lo_pos n) (S.scale_bounds hx).1
  rw [bits_pow] at hscale
  have h1 := bits_le (S.scale_pos hx) (S.scale_le_one hx)
  rw [bits_one] at h1
  have hcost : D * loss S.scale x ≤ loss S.scale x :=
    mul_le_of_le_one_left (neg_nonneg.mpr h1) hD1
  have hup := S.bits_Z_upper hD n
  change bits (part (S.maps n) S.scale D) ≤ _ at hup
  apply (bits_le_iff (by positivity) hpos).mp
  rw [bits_two_rpow, massExponent]
  unfold loss at hcost hsur
  linarith only [hsur, hscale, hcost, hup]

/-- Admissibility conditions for the target in the multiple-slot bound. -/
structure Target (n : ℕ) (p : α → ℝ) : Prop where
  support : ∀ x ∉ S.maps n, p x = 0
  total : ∑ x ∈ S.maps n, p x = 1
  mass : ∀ x ∈ S.maps n, (2 : ℝ) ^ (-(S.massExponent * n)) ≤ p x

theorem gibbs_target {D : ℝ} (hD : 0 ≤ D) (hD1 : D ≤ 1) (n : ℕ) :
    S.Target n (gibbs (S.maps n) S.scale D) where
  support := fun _ hx => gibbs_not_mem hx
  total := gibbs_sum (S.maps_nonempty n) (fun _ h => S.scale_pos h) D
  mass := fun _ h => S.gibbs_mass_lower hD hD1 h

/-- Selection works separately at every positive length, including one
chosen on a subsequence by an external packet construction. -/
theorem select_level {D : ℝ} (hD : 0 ≤ D) (hD1 : D ≤ 1)
    {n : ℕ} (hn : 0 < n) :
    ∃ p : α → ℝ, S.Target n p ∧
      entropy (S.maps n) p - D * meanLoss (S.maps n) p S.scale = bits (S.Z D n) ∧
      S.pressure D * n ≤ entropy (S.maps n) p - D * meanLoss (S.maps n) p S.scale := by
  have he := gibbs_gain (S.maps_nonempty n) (fun _ h => S.scale_pos h) D
  exact ⟨_, S.gibbs_target hD hD1 n, he, (S.pressure_le_level hD hn).trans_eq he.symm⟩

end DistinctPressure.Pressure.System
