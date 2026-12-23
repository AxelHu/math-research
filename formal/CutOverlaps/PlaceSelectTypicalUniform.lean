import CutOverlaps.PlaceSelectTypicalCount

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Variation
namespace Typical
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    (p : Law A) (erg : Ergodic (shift 1) p.μ)

theorem early {u : ℕ → ℝ} {ε : ℝ} (pos : 0 < ε)
    (law : ∀ᶠ j : ℕ in atTop, |u j| ≤ ε*j) :
    ∀ᶠ n : ℕ in atTop, ∀ j ≤ n, |u j| ≤ ε*n := by
  obtain ⟨m,late⟩ := eventually_atTop.1 law
  have init : ∀ᶠ n : ℕ in atTop, ∀ j ∈ Iio m, |u j| ≤ ε*n :=
    (eventually_all_finite (finite_Iio _)).mpr fun j _ =>
      ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop pos).eventually
        (eventually_ge_atTop _)
  filter_upwards [init] with n hn
  intro j hj
  rcases lt_or_ge j m with h|h
  · exact hn j h
  exact (late j h).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hj) pos.le)

def family (ε : ℝ) (n : ℕ) : Set (List A) := {w | w.length = n ∧ ∀ j ≤ n, ∀ a,
    |((w.take j).count a:ℝ) - freq p a * j| ≤ ε*n}

include erg in
theorem eventual {ε : ℝ} (pos : 0 < ε) :
    ∀ᵐ x ∂p.μ, ∀ᶠ n : ℕ in atTop, List.ofFn (block 0 n x) ∈ family p ε n := by
  filter_upwards [ae_all_iff.mpr (fun a => point p erg a pos)] with x hx
  have every : ∀ᶠ n : ℕ in atTop, ∀ a : A, ∀ j ≤ n,
      |((List.ofFn (block 0 j x)).count a:ℝ) - freq p a * j| ≤ ε*n :=
    eventually_all.mpr fun a => early pos (hx a)
  filter_upwards [every] with n hn
  refine ⟨List.length_ofFn,fun j hj a => ?_⟩
  rw [truncate x hj]
  exact hn a j hj

include erg in
theorem rare {ε : ℝ} (pos : 0 < ε) :
    Tendsto (fun n : ℕ => (p.window n).real {w | List.ofFn w ∉ family p ε n}) atTop (𝓝 0) := by
  let missed (n : ℕ) : Set (Word A n) := {w | List.ofFn w ∉ family p ε n}
  have ms (n : ℕ) := Set.Finite.measurableSet (toFinite (missed n))
  have lim := Dictionary.Past.rare_events p.μ
    (B := fun n => block 0 n ⁻¹' missed n)
    (fun n => (measurable_block _ _) (ms n))
    (by
      filter_upwards [eventual p erg pos] with x hx
      filter_upwards [hx] with n hn
      exact fun bad => bad hn)
  exact lim.congr' (Eventually.of_forall fun n => (p.window_map n).measureReal_preimage
    (ms n).nullMeasurableSet)

end Typical
end Variation

end CutOverlaps.History.Sets
