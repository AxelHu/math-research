import CutOverlaps.PairCurveModel
import CutOverlaps.HistoryComplexBlocks
import CutOverlaps.PairProduct

/-! The same real locus works for every positive block length.
A non-affine letter survives by placing the linear generator
at all other positions of its block. -/

noncomputable section
open Set Function RealMultipliers MobiusOverlaps.Cuts
namespace CutOverlaps.Curve.Model
open TestGeometry Components

variable {A : Type*} [Nonempty A] {Ω : Set ℂ} {f : A → ℂ → ℂ}
    (m : Model Ω f) {L : ℕ}

include m in
theorem not_straight (pos : 0 < L) :
    ¬Straight Ω (product f : Word A L → ℂ → ℂ) := by
  intro linear
  apply m.bent
  intro a
  cases L with
  | zero => exact False.elim (Nat.lt_irrefl _ pos)
  | succ n =>
    let u := Fin.append (fun _ : Fin n => m.ref) (fun _ : Fin 1 => a)
    obtain ⟨c,b,eq⟩ := linear u
    have nz := pow_ne_zero n (Complex.ofReal_ne_zero.mpr (abs_pos.mp m.size.1))
    refine ⟨c/(m.ratio:ℂ)^n,b/(m.ratio:ℂ)^n,fun z hz => ?_⟩
    have key := eq z hz
    unfold u at key
    rw [product_append,product_repeat,product_one,comp_apply,
      m.powers n _ ((m.family.letter a).maps hz)] at key
    rw [div_mul_eq_mul_div,←add_div,←key,mul_div_cancel_left₀ _ nz]

def blocked (pos : 0 < L) : Model Ω (product f : Word A L → ℂ → ℂ) where
  family := History.blocked_family m.family pos
  bounded := m.bounded
  E := m.E
  openE := m.openE
  origin := m.origin
  inside := m.inside
  closed := m.closed
  stable u := compose_invariant m.stable L (extend u)
  ref := fun _ => m.ref
  ratio := m.ratio^L
  size := by
    rw [abs_pow]
    exact ⟨pow_pos m.size.1 _,pow_lt_one₀ m.size.1.le m.size.2 pos.ne'⟩
  linear z hz := by rw [product_repeat,m.powers _ _ hz,Complex.ofReal_pow]
  bent := m.not_straight pos

end CutOverlaps.Curve.Model
