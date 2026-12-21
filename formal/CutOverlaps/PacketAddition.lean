import CutOverlaps.PacketCarry

/-! All coordinate directions can be tested against the same
independent packet. Its largest axis gives a gain of order log M. -/

noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace CutOverlaps.Dictionary.Packet

open MeasureTheory Cells
variable {K F : Type*} [Fintype K] [MeasurableSpace F] [MeasurableSingletonClass F]
variable [Finite F] (P : Measure F) [IsProbabilityMeasure P]
variable {H : Type*} [MeasurableSpace H] [MeasurableSingletonClass H] [Finite H]
variable (Q : Measure H) [IsProbabilityMeasure Q]

def carries (d : ℕ) := (d:ℝ) + ((d-1:ℕ):ℝ)

theorem grid_sum (M : ℕ) (j : K) (C : F → K → ℝ) (G : H → K → ℝ) :
    price P (fun x => visible M j (C x)) +
      (price Q (fun y => mesh M (G y)) - price Q (fun y => visible M j (G y))) -
        carries (Fintype.card K) ≤
      price (P.prod Q) (fun z => mesh M (C z.1+G z.2)) := by
  rw [←fst_price P Q,←snd_price P Q,←snd_price P Q]
  let c (z : F × H) := C z.1
  let g (z : F × H) := G z.2
  refine wiring (P.prod Q) _ _ _ _ _ (independent_labels P Q C (fun y => mesh M (G y)))
    ?_ (full_mesh (P.prod Q) M c g) (transverse_mesh (P.prod Q) M c g j)
  intro z w hw
  exact congrArg (visible M j) (show C w.1 = C z.1 from hw)

variable {E : Type*} {m M : ℕ} {p : Fin m → Law E}
variable {V : Terms p K} {σ : K → ℝ}

def arrayLoss (d : ℕ) := dimLoss d + carries d

theorem packet_add (hM : 0 < M)
    (hc : centred V) (hs : small V M) (hd : diagonal V σ)
    (hσ : ∀ j, 0 ≤ σ j) (h₂ : ∀ j, σ j ≤ 2) (j : K) (C : F → K → ℝ) :
    price P (fun x => visible M j (C x)) + span M (σ j) -
      arrayLoss (Fintype.card K) ≤
      price (P.prod (Narrow.copies p)) (fun z => mesh M (C z.1+packetSum V z.2)) := by
  unfold arrayLoss
  linarith only [line_gain hM hc hs hd hσ h₂ j,
    grid_sum P (Narrow.copies p) M j C (packetSum V)]

end CutOverlaps.Dictionary.Packet
