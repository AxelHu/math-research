import CutOverlaps.PacketGainTraceHit
import Mathlib.Data.Prod.Lex

/-! Lexicographic order of slots. Every spelling remains distinguished. -/

noncomputable section
open Set Metric Filter Topology CutOverlaps MobiusOverlaps.Cuts
open CutOverlaps.Components CutOverlaps.Phase
open HolomorphicOverlaps AnalyticOverlaps.Field
open scoped Classical Pointwise
namespace DistinctPressure.PacketGain.Guarding
open Pressure Pressure.Interval

variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ}
    {φ : σ → ℂ → ℂ} {n : ℕ}

namespace Atlas
variable {r : Atlas G}
namespace Reserve
variable (a : r.Reserve) {I J : Type} [LinearOrder J] (e : I ≃ (J → a.S.A))
    {m k : ℕ}
open Line CollisionSum AnalyticOverlaps.Guard
variable {d l : ℕ}
local notation "Z" => Row (Word a.S.A l) d
local notation "Y" => Fin d ×ₗ Fin l

def positions (d l : ℕ) : Row (Word a.S.A l) d ≃ ((Fin d ×ₗ Fin l) → a.S.A) where
  toFun x p := x (ofLex p).1 (ofLex p).2
  invFun f i j := f (toLex (i,j))
  left_inv _ := rfl
  right_inv _ := rfl

theorem mass (x : Z) :
    wordLaw (Iid.weight a.S.ν (n := l)) d x = flat x := by
  simp only [wordLaw,Iid.weight,a.fair,flat,Row,Word,Fintype.card_fun,Fintype.card_fin,
    Nat.cast_pow,Finset.prod_const,Finset.card_univ,inv_pow]

def factor := Real.exp (-a.c/4)

theorem positive : 0 ≤ a.factor := (Real.exp_pos _).le

theorem decay : a.factor < 1 := by
  unfold factor
  exact Real.exp_lt_one_iff.mpr (by linarith [a.pay])

theorem exponent (s : ℕ) :
    Real.exp (-(((s*l:ℕ):ℝ)*a.c)/2) = (a.factor^l)^(2*s) := by
  unfold factor
  rw [←Real.exp_nat_mul,←Real.exp_nat_mul]
  push_cast
  congr 1
  ring

end Reserve
end Atlas
end DistinctPressure.PacketGain.Guarding
