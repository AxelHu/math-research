import CutOverlaps.JunctionMinimum
import CutOverlaps.JunctionMoments

/-! The numerical consequences, including the zero-dimensional
ambient case and a single common state. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}

namespace Cost
open Similarities Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {g : SimInput A E} {U V W : Submodule ℝ E} {u v w : List A}
variable {x y : Path A} {n m k : ℕ} {L : AffineSubspace ℝ E}

variable [Fintype A] [Nonempty A] [FiniteDimensional ℝ E]

variable [MeasurableSingletonClass A] [MeasurableSpace E] [BorelSpace E]
    {S : Similarities A E}

omit [Fintype A] [Nonempty A] [MeasurableSingletonClass A] in
theorem has_state (fin : p.active.Finite) : 0 < p.active.ncard := by
  obtain ⟨x,hx⟩ := p.active_ae.exists
  exact (ncard_pos fin).mpr ⟨_,hx⟩

variable (h : Full p) (fin : p.active.Finite) (e : Ambient p S)
    (bd : S.bounded) (proof : S.Conclusion p)
include h fin e bd proof

theorem small (l : actual p S ≤ 1) : actual p S = B p S := by
  apply le_antisymm (to_constant e proof)
  by_cases y : actual p S < finrank ℝ E
  · obtain ⟨k,lo,up⟩ := integer h fin e bd proof y
    have z : k < 1 := by exact_mod_cast lo.trans_le l
    simpa [show k = 0 by omega] using up
  exact (capped e).trans (not_lt.mp y)

theorem nonzero (hd : 0 < finrank ℝ E) : 0 < actual p S := by
  by_cases y : actual p S < finrank ℝ E
  · obtain ⟨k,lo,_⟩ := integer h fin e bd proof y
    exact (Nat.cast_nonneg k).trans_lt lo
  exact (Nat.cast_pos.mpr hd).trans_le (not_lt.mp y)

theorem rounded (d : B p S = finrank ℝ E) :
    (ceiling (finrank ℝ E) p.active.ncard : ℝ) ≤ actual p S := by
  have pm := has_state fin
  by_cases y : actual p S < finrank ℝ E
  · obtain ⟨k,lo,up⟩ := integer h fin e bd proof y
    rw [d] at up
    exact le_of_not_gt fun z => z.ne (squeezed pm up lo z.le).1
  exact (Nat.cast_le.mpr (ceiling_le _ pm)).trans (not_lt.mp y)

theorem equality_case (d : B p S = finrank ℝ E)
    (hd : 2 ≤ finrank ℝ E) (hm : 2 ≤ p.active.ncard)
    (u : actual p S ≤ ceiling (finrank ℝ E) p.active.ncard) :
    ∃ k : ℕ, 0 < k ∧ finrank ℝ E = p.active.ncard*k + 1 ∧ actual p S = k + 1 := by
  obtain ⟨k,lo,up⟩ := integer h fin e bd proof (u.trans_lt (Nat.cast_lt.mpr (ceiling_lt hd hm)))
  rw [d] at up
  obtain ⟨eq,condition⟩ := squeezed (has_state fin) up lo u
  obtain ⟨e₁,e₂⟩ := condition hm
  refine ⟨k,?_,e₂,by rw [eq,←e₁,Nat.cast_add,Nat.cast_one]⟩
  by_contra! no
  rw [Nat.eq_zero_of_le_zero no,mul_zero] at e₂
  omega

end Cost

end CutOverlaps.History.Junction
end

/-! The finite-state cost theorem and ordinary formula at a strict
weak second moment, using the common state of the actual law. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}

namespace Cost
open Similarities Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {g : SimInput A E} {U V W : Submodule ℝ E} {u v w : List A}
variable {x y : Path A} {n m k : ℕ} {L : AffineSubspace ℝ E}

variable [Fintype A] [Nonempty A] [FiniteDimensional ℝ E]

variable [MeasurableSingletonClass A] [MeasurableSpace E] [BorelSpace E]
    {S : Similarities A E}

structure Bounds (p : Law A) (S : Similarities A E) : Prop where
  full : Ambient p S
  rates : ∀ V, (∀ a, direction (S.f a) V = V) →
    Tendsto (fun n : ℕ => S.entropy p V n / n) atTop (𝓝 (S.speed p V))
  minimum : IsLeast (S.ordinary p ⊥) (B p S)
  exact : Ball.Hausdorff (S.measure p) (actual p S)
  first : actual p S ≤ B p S
  upper : B p S ≤ finrank ℝ E
  cost : actual p S < finrank ℝ E → ∃ k : ℕ, (k : ℝ) < actual p S ∧
    B p S ≤ actual p S + ((p.active.ncard : ℝ)-1)*k
  positive : 0 < finrank ℝ E → 0 < actual p S
  small : actual p S ≤ 1 → actual p S = B p S
  lower : B p S = finrank ℝ E →
    (⌈(finrank ℝ E : ℝ) / p.active.ncard⌉₊ : ℝ) ≤ actual p S
  border : B p S = finrank ℝ E → 2 ≤ finrank ℝ E → 2 ≤ p.active.ncard →
    actual p S ≤ (⌈(finrank ℝ E : ℝ) / p.active.ncard⌉₊ : ℝ) →
    ∃ k : ℕ, 0 < k ∧ finrank ℝ E = p.active.ncard*k + 1 ∧ actual p S = k + 1

theorem bounds (h : Full p) (a : Spans g) (fin : p.active.Finite)
    (proof : g.system.Conclusion p) : Bounds p g.system := by
  have e := ambient h a fin
  exact ⟨e,fun _ => speed_limit e,ordinary e,proof.exact,to_constant e proof,capped e,
    integer h fin e g.bounded proof,nonzero h fin e g.bounded proof,
    small h fin e g.bounded proof,rounded h fin e g.bounded proof,
    equality_case h fin e g.bounded proof⟩

theorem quarter (h : Full p) (a : Spans g) (c : IsPreconnected (rotations g))
    (proof : g.system.Conclusion p) (bdd : IsBoundedUnder (· ≤ ·) atTop (Touch.stat p))
    (low : limsup (Touch.stat p) atTop < 1/4) : Formula p g.system :=
  connected h a (Touch.finite_of_quarter p bdd low) c proof

theorem weak (h : Full p) (a : Spans g) (c : IsPreconnected (rotations g))
    (proof : g.system.Conclusion p) {r : ℝ} (l : r < 1/4)
    (low : ∀ᶠ u in atTop, Touch.stat p u ≤ r) : Formula p g.system := by
  have fin : p.active.Finite := by
    by_contra inf
    obtain ⟨_,i,j⟩ := ((Touch.frequent p inf l).and_eventually low).exists
    exact i.not_ge j
  exact connected h a fin c proof

end Cost

end CutOverlaps.History.Junction
end
