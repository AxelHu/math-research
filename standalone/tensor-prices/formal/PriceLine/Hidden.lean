module

public import PriceLine.Quadratic
public import PriceLine.Protocol

/-!
# From the traveling gate to the hidden middle square

The control letters are a and b. The spectator e indexes the remaining
labels of the code. On the support of the input, the two controls equal
the readings at s and t. Five local square phases and one product gate
then yield the phase of the squared middle coefficient.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Line.Weyl

open Finset

variable {K E X : Type*} [Field K] [PseudoMetricSpace X]

def diagonal (ω : K → ℂ) (f : E → K) (ψ : Wave K K E) : Wave K K E :=
  fun a b e => ω (f e) * ψ a b e

structure Phases (ω : K → ℂ) : Prop where
  unit : ∀ t, ‖ω t‖ = 1
  add : ∀ t a, ω (t+a) = ω t * ω a

variable {ω : K → ℂ} {P : Wave K K E → ℝ}

theorem Phases.zero (h : Phases ω) : ω 0 = 1 := by
  have hn : ω 0 ≠ 0 := norm_ne_zero_iff.mp ((h.unit 0).symm ▸ one_ne_zero)
  apply mul_left_cancel₀ hn
  rw [← h.add,zero_add,mul_one]

theorem Phases.product (h : Phases ω) (c : K) :
    Character (fun b a => ω (c*a*b)) where
  unit _ _ := h.unit _
  add _ _ _ := by rw [mul_add,add_mul,h.add]

theorem Phases.local_sum (h : Phases ω) {L : Fin 5 → E → K}
    (hl : ∀ i c ψ, P (diagonal ω (fun e => c*(L i e)^2) ψ) = P ψ)
    (u : Fin 5 → K) (ψ : Wave K K E) (S : Finset (Fin 5)) :
    P (diagonal ω (fun e => ∑ i ∈ S, u i * (L i e)^2) ψ) = P ψ := by
  induction S using Finset.induction_on with
  | empty =>
    have he : diagonal ω (fun _ => 0) ψ = ψ := by
      funext a b e
      simp only [diagonal,h.zero,one_mul]
    simp only [sum_empty,he]
  | @insert i S hi ih =>
    let V := diagonal ω (fun e => ∑ j ∈ S, u j * (L j e)^2) ψ
    have he : diagonal ω (fun e => ∑ j ∈ insert i S, u j * (L j e)^2) ψ =
        diagonal ω (fun e => u i * (L i e)^2) V := by
      funext a b e
      simp only [V,diagonal,sum_insert hi,h.add,mul_assoc]
    rw [he,hl]
    exact ih

variable {x : Fin 4 → X} {pair : K → K → ℂ} {w : ℝ}
variable {Q : X → Packet K K E → ℝ} {ψ : Wave K K E}
variable {r : Fin 5 → K} {s t : K}

theorem Rules.hidden (h : Rules x pair w P Q) (hω : Phases ω) (hψ : ψ ≠ 0)
    (hr : Function.Injective r) (hst : s ≠ t) (u v z : E → K)
    (hs : ∀ a b e, ψ a b e ≠ 0 →
      a = reading s (u e) (v e) (z e) ∧ b = reading t (u e) (v e) (z e))
    (hl : ∀ i c W, P (diagonal ω (fun e => c*(reading (r i) (u e) (v e) (z e))^2) W) = P W) :
    |P (diagonal ω (fun e => (v e)^2) ψ) - P ψ| ≤ detour x * w := by
  obtain ⟨coeff,hcoeff⟩ := isolate_square hr hst
  let L (i : Fin 5) (e : E) := reading (r i) (u e) (v e) (z e)
  let c := -2 * ((s-t)^2)⁻¹
  let χ : K → K → ℂ := fun b a => ω (c*a*b)
  have he : diagonal ω (fun e => (v e)^2) ψ =
      diagonal ω (fun e => ∑ i, coeff i * (L i e)^2) (twist χ ψ) := by
    funext a b e
    by_cases hn : ψ a b e = 0
    · simp [diagonal,twist,hn]
    obtain ⟨ha,hb⟩ := hs a b e hn
    rw [diagonal,diagonal,twist,hcoeff (u e) (v e) (z e),hω.add,mul_assoc,ha,hb]
  rw [he,hω.local_sum (L := L) hl]
  exact h.price (hω.product c) hψ

end PhasePrices.Line.Weyl
