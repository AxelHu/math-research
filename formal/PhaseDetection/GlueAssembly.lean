import PhaseDetection.GlueArithmetic
import PhaseDetection.GlueJoin

/-!
# Two- and three-block tests with an explicit row bound

A probe is reusable regardless of the dimension of its parameter kernel.
This is why a second application of the same join suffices for a
three-block test. The new probe works for every quadratic form at once.
-/

namespace PhaseDetection.Glue

open Refinement

variable {p : ℕ} [Fact p.Prime] {V J I H : Type*} [AddCommGroup V] [Module (ZMod p) V]
variable {L : J → V →ₗ[ZMod p] ZMod p}
variable {a b : QuadraticForm (ZMod p) V → ZMod p}

/-- Construct actual permutations on the two input index sets together
with a finite set of auxiliary identity rows. The first permutations
retain their block structure. -/
theorem mix_probes [Fintype I] [Fintype H]
    (hinj : ∀ x y, (∀ j, L j x = L j y) → x = y)
    (hodd : Odd p) (h : Wiring L) (P : Probe L I a) (B : Probe L H b) (s : ZMod p) :
    ∃ (R : Finset V) (C : Probe L (I ⊕ H ⊕ R) (fun Q => a Q + b Q * s^2)),
      R.card ≤ rows p ∧ C.first = parallel P.first (parallel B.first (fun _ => Equiv.refl _)) ∧
      C.col = P.col ∧ C.lo = .inl P.lo ∧ C.hi = .inl P.hi := by
  obtain ⟨r, R, sign, size, link⟩ := connect hodd h P.col B.col s
  rw [← sign]
  obtain ⟨C, first, col, lo, hi, _⟩ := join hinj P B r R link
  exact ⟨R, C, size, first, col, lo, hi⟩

/-- Direct two-block coefficient, with the additional cost independent of
the sizes of the input tests and of the number of readouts. -/
theorem Available.mix {n m : ℕ} (ha : Available L n a) (hb : Available L m b)
    (hinj : ∀ x y, (∀ j, L j x = L j y) → x = y)
    (hodd : Odd p) (h : Wiring L) (s : ZMod p) :
    Available L (n + m + rows p) (fun Q => a Q + b Q * s^2) := by
  obtain ⟨k, hk, ⟨P⟩⟩ := ha
  obtain ⟨l, hl, ⟨B⟩⟩ := hb
  obtain ⟨R, C, hc, _⟩ := mix_probes hinj hodd h P B s
  apply C.available
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_coe]
  omega

/-- The second block is used twice with independent gains, for zero tests
of an arbitrary linear combination. -/
theorem Available.mix_three {n m : ℕ} (ha : Available L n a) (hb : Available L m b)
    (hinj : ∀ x y, (∀ j, L j x = L j y) → x = y)
    (hodd : Odd p) (h : Wiring L) (s t : ZMod p) :
    Available L (n + 2*m + 2*rows p) (fun Q => a Q + b Q * s^2 + b Q * t^2) := by
  rw [show n + 2*m + 2*rows p = n + m + rows p + m + rows p by omega]
  exact (ha.mix hb hinj hodd h s).mix hb hinj hodd h t

end PhaseDetection.Glue
