import PhaseDetection.Circuits
import PhaseDetection.LocalComplex
import PhaseDetection.Reverse
import PhaseDetection.Rank

/-!
# Bounded comparison with arbitrary local circle phases

The statements below use the order defined from balanced tables.
They assume connectivity in the sense of common linear circuits, and
conclude with factorization of a complex phase. No knowledge of the
orders or internal representations of the local factors is required.
-/

namespace PhaseDetection

open Glue Refinement

variable {p : ℕ} [Fact p.Prime] {V J : Type*} [AddCommGroup V] [Module (ZMod p) V]
variable [Fintype V] [Fintype J] [Nonempty J]

/-- The hidden detection order, enlarged only if needed to include
the three-row probes for exposed directions. -/
noncomputable def probeOrder (L : J → V →ₗ[ZMod p] ZMod p) : ℕ :=
  max (detectionOrder L) 3

omit [Fintype J] [Nonempty J] in
theorem probeOrder_complete (L : J → V →ₗ[ZMod p] ZMod p) : Complete L (probeOrder L) :=
  fun Q hq he => detectionOrder_complete L Q hq (he.mono (le_max_left _ _))

/-- The two-block comparison order. -/
noncomputable def complexBound (L : J → V →ₗ[ZMod p] ZMod p) : ℕ :=
  2 * probeOrder L + rows p

/-- A third block is unnecessary if every scalar is a signed square. -/
noncomputable def absoluteBound (L : J → V →ₗ[ZMod p] ZMod p) : ℕ :=
  if p % 4 = 3 then complexBound L else 3 * probeOrder L + 2 * rows p

variable {L : J → V →ₗ[ZMod p] ZMod p} {ψ : AddChar (ZMod p) ℂ}
variable {Q R : QuadraticForm (ZMod p) V}

section

variable (hinj : ∀ x y, (∀ j, L j x = L j y) → x = y)
    (hdim : 2 ≤ Module.finrank (ZMod p) V) (hc : Connected L)
    (hodd : Odd p) (hψ : ψ.IsPrimitive)

include hinj hdim hc hodd hψ

/-- Equality of complex observations for arbitrary quadratic forms through the stated order is equivalent
to one nonzero square multiplier modulo local unit factors. -/
theorem compare_complex :
    Agree L ψ Q R (complexBound L) id ↔
    ∃ u : ZMod p, u ≠ 0 ∧ Local.Products L (ψ ∘ (R - u^2 • Q)) := by
  rw [complexBound, complex_iff hinj hodd (hc.wiring hinj hdim) hψ (Or.inr (show 3 ≤ probeOrder L from le_max_right _ _))
    (probeOrder_complete L)]
  exact exists_congr fun u =>
    and_congr_right fun _ => Local.invisible_iff_products L _ hψ

theorem compare_odd {r : ℕ} (h : Odd r) :
    Agree L ψ Q R (complexBound L) (· ^ r) ↔
    ∃ u : ZMod p, u ≠ 0 ∧ Local.Products L (ψ ∘ (R - u^2 • Q)) := by
  rw [complexBound, odd_iff hinj hodd (hc.wiring hinj hdim) hψ (Or.inr (show 3 ≤ probeOrder L from le_max_right _ _))
    (probeOrder_complete L) h]
  exact exists_congr fun u =>
    and_congr_right fun _ => Local.invisible_iff_products L _ hψ

/-- Absolute observations identify a single projective class. -/
theorem compare_absolute :
    Agree L ψ Q R (absoluteBound L) (‖·‖) ↔
    ∃ u : ZMod p, u ≠ 0 ∧ Local.Products L (ψ ∘ (R - u • Q)) := by
  have hw := hc.wiring hinj hdim
  have he : (∃ u : ZMod p, u ≠ 0 ∧ Invisible L (R - u • Q)) ↔
      ∃ u : ZMod p, u ≠ 0 ∧ Local.Products L (ψ ∘ (R - u • Q)) :=
    exists_congr fun u => and_congr_right fun _ => Local.invisible_iff_products L _ hψ
  rw [← he, absoluteBound]
  split_ifs with hp
  · have hm : ¬IsSquare (-1 : ZMod p) := by
      rw [FiniteField.isSquare_neg_one_iff, ZMod.card]
      exact not_not.mpr hp
    exact norm_iff_signed hinj hodd hw hm hψ (Or.inr (show 3 ≤ probeOrder L from le_max_right _ _)) (probeOrder_complete L)
  · exact norm_iff hinj hodd hw hψ (Or.inr (show 3 ≤ probeOrder L from le_max_right _ _)) (probeOrder_complete L)

theorem compare_even {r : ℕ} (h : Even r) (hr0 : r ≠ 0) :
    Agree L ψ Q R (absoluteBound L) (· ^ r) ↔
    ∃ u : ZMod p, u ≠ 0 ∧ Local.Products L (ψ ∘ (R - u • Q)) := by
  constructor
  · intro agree
    apply (compare_absolute hinj hdim hc hodd hψ).mp
    exact fun k hk π τ => norm_eq_of_pow_eq hr0 (agree k hk π τ)
  · rintro ⟨u, hu, hl⟩
    exact agree_even_of_scale hu h (hl.invisible hψ) _

end

end PhaseDetection
