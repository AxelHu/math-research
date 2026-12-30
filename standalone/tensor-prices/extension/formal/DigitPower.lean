module

public import DigitAverage
public import OrderedGluing.CyclicSharp

/-!
# A one-shot gap and a simultaneous lower bound at every block length
-/

@[expose] public section

noncomputable section
namespace OrderedPhases.Defect

open Finset Power

variable {p : ℕ} [hp : Fact p.Prime] {X D I N : Type}

namespace Digits

variable {Y : Type} [CommGroup Y] [DecidableEq Y] [Fintype Y] (v : Digits p Y)
    (e : Y → D) (he : Function.Injective e)

omit [DecidableEq Y] in
include he in
theorem arbitrary_law [Fintype N] [DecidableEq N] (μ : Law (N → Fin 3 → Y)) :
    radius p ≤ value (jointReadouts (fun j x => e (v.readout j x))) μ
      (jointPhase (fun _ => phase v.total)) := by
  apply lower_uniform (fun i x => v.low (x i)) (fun i x => v.high (x i)) v.total
    _ (fun _ => rfl)
  · intro i a
    refine ⟨fun y => v.low (Function.invFun e y),fun x => ?_⟩
    dsimp only
    rw [Function.leftInverse_invFun he]
    exact v.readout_low i a x
  · intro i a
    refine ⟨fun y => v.high (Function.invFun e y),fun x => ?_⟩
    dsimp only
    rw [Function.leftInverse_invFun he]
    exact v.readout_high i a x

theorem strict [Fintype D] (μ : Law (Fin 3 → Y)) (hμ : ∀ x, 0 < μ.mass x) :
    value (fun j x => e (v.readout j x)) μ (phase v.total) < 1 := by
  classical
  exact lt_of_le_of_ne (value_le _ _ _)
    (mt (perfect_iff μ _ _ hμ).mp
      (no_factor _ _ v.witness (v.witness_balanced e) v.witness_mass))

include he in
theorem fails [Finite D] :
    ¬ Power.Uniform (fun j x => e (v.readout j x))
      (1 / Fintype.card (Fin 3 → Y)) := by
  classical
  let _ : Fintype D := Fintype.ofFinite D
  let μ := Power.Residues.flatLaw (Fin 3 → Y)
  intro hu
  obtain ⟨b,_,hb,h⟩ := Power.decay μ _ (phase v.total) hu (by positivity)
    (fun _ => le_rfl) (no_factor _ _ _ (v.witness_balanced e) v.witness_mass)
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (radius_pos (p := p)) hb
  exact (not_lt_of_ge ((v.arbitrary_law e he
    (jointLaw (fun _ : Fin n => μ))).trans (h n))) hn

end Digits
end OrderedPhases.Defect
