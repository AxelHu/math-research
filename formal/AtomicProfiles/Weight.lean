import AtomicProfiles.Length
import Mathlib.Order.Interval.Finset.Nat

/-! The finite maximum defining the weight of a general increasing cost. -/

noncomputable section
namespace AtomicProfiles
open Finset Real

structure Doubling (Φ : ℝ → ℝ) (D : ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ Φ x
  mono : Monotone Φ
  ratio : 1 ≤ D
  twice : ∀ x, 1 ≤ x → Φ (2*x) ≤ D * Φ x

def weight (Φ : ℝ → ℝ) (n : ℕ) :=
  if hn : 0 < n then
    (Icc 1 n).sup' ⟨n, mem_Icc.mpr ⟨hn, le_rfl⟩⟩ (fun k => Φ (bits n k) / k)
  else 0

variable {Φ : ℝ → ℝ} {D : ℝ} {k n : ℕ}

lemma weight_attained (Φ : ℝ → ℝ) (hn : 0 < n) :
    ∃ k, 0 < k ∧ k ≤ n ∧ weight Φ n = Φ (bits n k) / k := by
  rw [weight, dif_pos hn]
  obtain ⟨k,hk,he⟩ := exists_mem_eq_sup'
    (s := Icc 1 n) ⟨n,mem_Icc.mpr ⟨hn,le_rfl⟩⟩ (fun k => Φ (bits n k) / k)
  exact ⟨k,(mem_Icc.mp hk).1,(mem_Icc.mp hk).2,he⟩

lemma le_weight (Φ : ℝ → ℝ) (hk : 0 < k) (hn : k ≤ n) :
    Φ (bits n k) ≤ weight Φ n * k := by
  apply (div_le_iff₀ (show 0 < (k:ℝ) by positivity)).mp
  rw [weight, dif_pos (hk.trans_le hn)]
  exact le_sup' (s := Icc 1 n) (fun i => Φ (bits n i) / i) (mem_Icc.mpr ⟨hk,hn⟩)

lemma weight_nonneg (h : Doubling Φ D) (n : ℕ) : 0 ≤ weight Φ n := by
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · simp [weight]
  obtain ⟨k,_,_,he⟩ := weight_attained Φ hn
  rw [he]
  exact div_nonneg (h.nonneg _) (Nat.cast_nonneg _)

lemma weight_mono (h : Doubling Φ D) : Monotone (weight Φ) := by
  intro n N hn
  rcases Nat.eq_zero_or_pos n with rfl|hp
  · simpa [weight] using weight_nonneg h N
  obtain ⟨k,hk,hle,he⟩ := weight_attained Φ hp
  rw [he]
  apply (div_le_iff₀ (show 0 < (k:ℝ) by positivity)).mpr
  exact (h.mono (bits_mono hk hp hn)).trans (le_weight Φ hk (hle.trans hn))

lemma weight_double (h : Doubling Φ D) (hn : 0 < n) :
    weight Φ (2*n) ≤ D * weight Φ n := by
  obtain ⟨k,hk,hkn,he⟩ := weight_attained Φ (show 0 < 2*n by positivity)
  rw [he]
  apply (div_le_iff₀ (show 0 < (k:ℝ) by positivity)).mpr
  have hD : 0 ≤ D := zero_le_one.trans h.ratio
  have h1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  rcases le_total k n with hle|hle
  · have h2 : bits (2*n) k ≤ 2 * bits n k := by
      rw [bits, Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc,
        log_mul (by norm_num) (by positivity), bits]
      have ht : 0 ≤ log ((n:ℝ)/k) :=
        log_nonneg ((one_le_div (by positivity)).mpr (by exact_mod_cast hle))
      have hl := log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
      nlinarith only [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg k),
        mul_nonneg (Nat.cast_nonneg k : (0:ℝ) ≤ k) ht]
    have h3 : 1 ≤ bits n k := (show 1 ≤ (k:ℝ) by exact_mod_cast hk).trans (bits_at_least hle)
    rw [mul_assoc]
    exact ((h.mono h2).trans (h.twice _ h3)).trans
      (mul_le_mul_of_nonneg_left (le_weight Φ hk hle) hD)
  · have h2 : bits (2*n) k ≤ 2 * (n:ℝ) := by simpa using bits_le hkn
    have h3 : Φ (n:ℝ) ≤ weight Φ n * k := by
      rw [← bits_full n hn]
      exact (le_weight Φ hn le_rfl).trans
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hle) (weight_nonneg h _))
    rw [mul_assoc]
    exact ((h.mono h2).trans (h.twice _ h1)).trans (mul_le_mul_of_nonneg_left h3 hD)

end AtomicProfiles
