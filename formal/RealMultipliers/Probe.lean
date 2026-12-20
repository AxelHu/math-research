import RealMultipliers.LogCompact
import RealMultipliers.WindowFacts
import RealMultipliers.Ratios

/-! A local observable obtained from the first letter of a finite word.
Its value uses a fixed anchor after the other letters of the word. -/
noncomputable section
open Set Function
namespace RealMultipliers
open Blocks

variable {ι : Type*} {Ω : Set ℂ} {φ : ι → ℂ → ℂ} {x : ℂ} {q A : ℝ}

def evaluation (φ : ι → ℂ → ℂ) (x : ℂ) : List ι → ℂ
  | [] => 1
  | i :: w => deriv (φ i) (word φ w x)

def approximant (φ : ι → ℂ → ℂ) (x : ℂ) (k : ℕ) (w : List ι) : ℂ :=
  ((cyclic k w).map (evaluation φ x)).prod

def refinement (φ : ι → ℂ → ℂ) (x : ℂ) (k : ℕ) (w : List ι) : ℂ :=
  evaluation φ x w / evaluation φ x (w.take k)

def DiameterRate (Ω : Set ℂ) (φ : ι → ℂ → ℂ) (q : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ w : List ι, w ≠ [] → ∀ y ∈ Ω, ∀ z ∈ Ω,
    dist (word φ w y) (word φ w z) ≤ C * q ^ w.length

theorem Family.core_stable (F : Family Ω φ) (w : List ι) :
    MapsTo (word φ w) (core Ω φ) (core Ω φ) := by
  by_cases hw : w = []
  · subst w; exact mapsTo_id _
  · exact fun _ hz => F.maps_core ⟨w, hw, rfl⟩ (F.core_subset hz)

theorem Family.core_nonempty (F : Family Ω φ) : (core Ω φ).Nonempty := by
  obtain ⟨p, hp⟩ := F.domain.conn.nonempty
  obtain ⟨i, _⟩ := F.moves p hp
  exact ⟨φ i p, F.maps_core (generator_subset (mem_range_self i)) hp⟩

/-- At depth n the error of the one-letter observation is at most A q^n. -/
structure Probe (Ω : Set ℂ) (φ : ι → ℂ → ℂ) (x : ℂ) (q A : ℝ) : Prop where
  family : Family Ω φ
  anchor : x ∈ core Ω φ
  pos : 0 < q
  lt_one : q < 1
  constant : 0 < A
  variation : ∀ (i : ι) (t : List ι), ∀ z ∈ core Ω φ,
    LogGap (deriv (φ i) (word φ t z)) (deriv (φ i) (word φ t x)) (A * q ^ t.length)

theorem Family.probe [Finite ι] (F : Family Ω φ) (hq : 0 < q) (hs : q < 1)
    (rate : DiameterRate Ω φ q) :
    ∃ x A, Probe Ω φ x q A := by
  obtain ⟨x, hx⟩ := F.core_nonempty
  obtain ⟨C, hC, hdiam⟩ := rate
  obtain ⟨L, hL, he⟩ := F.log_lipschitz F.core_compact F.core_subset
  obtain ⟨B, hB, hb⟩ := F.log_oscillation F.core_compact F.core_subset
  refine ⟨x, max B (L*C), F, hx, hq, hs, by positivity, fun i t z hz => ?_⟩
  by_cases ht : t = []
  · subst t
    rw [List.length_nil, pow_zero, mul_one]
    exact (hb z hz x hx [i]).mono (le_max_left _ _)
  · apply (he _ (F.core_stable t hz) _ (F.core_stable t hx) [i]).mono
    calc
      _ ≤ L * (C * q ^ t.length) :=
        mul_le_mul_of_nonneg_left (hdiam t ht z (F.core_subset hz) x (F.core_subset hx)) hL.le
      _ ≤ _ := by rw [← mul_assoc]; gcongr; exact le_max_right _ _

namespace Probe
variable (P : Probe Ω φ x q A)
include P

theorem nonzero (w : List ι) : evaluation φ x w ≠ 0 := by
  cases w with
  | nil => exact one_ne_zero
  | cons i w =>
    exact P.family.word_regular [i] (P.family.core_subset (P.family.core_stable w P.anchor))

theorem step {k : ℕ} {b : List ι} (hb : b.length = k+2) :
    LogGap (refinement φ x (k+1) b) 1 (A * q ^ k) := by
  cases b with
  | nil => simp at hb
  | cons i w =>
    unfold refinement
    apply LogGap.cancel _ (P.nonzero _)
    rw [List.take_succ_cons, evaluation, evaluation]
    have hlen : (w.take k).length = k := by
      rw [List.length_cons] at hb
      rw [List.length_take, Nat.min_eq_left (by omega)]
    have he := P.variation i (w.take k) _ (P.family.core_stable (w.drop k) P.anchor)
    have eh : word φ (w.take k) (word φ (w.drop k) x) = word φ w x := by
      change (word φ (w.take k) ∘ word φ (w.drop k)) x = _
      rw [← word_append, List.take_append_drop]
    rw [eh, hlen] at he
    exact he

theorem factor (k : ℕ) (w : List ι) :
    approximant φ x (k+1) w =
      ((cyclic (k+1) w).map (refinement φ x k)).prod * approximant φ x k w := by
  have he : ∀ b, evaluation φ x b = refinement φ x k b * evaluation φ x (b.take k) :=
    fun b => (div_mul_cancel₀ _ (P.nonzero _)).symm
  unfold approximant
  conv_lhs => rw [show evaluation φ x = fun b => refinement φ x k b *
    evaluation φ x (b.take k) from funext he]
  rw [List.prod_map_mul]
  congr 1
  have hm := cyclic_truncate w (Nat.le_succ k)
  apply congrArg List.prod
  simpa only [List.map_map, Function.comp_def] using congrArg (List.map (evaluation φ x)) hm

end Probe
end RealMultipliers
