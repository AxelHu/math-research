import CutOverlaps.PlaceSelectBalanceEnergy

noncomputable section
open Set Filter Topology RealMultipliers MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Guard
open DistinctPressure.Pressure

namespace Balance
variable {A : Type*} {q : Sim.Frame A} {Ω K : Set ℂ} {F : OpenFamily Ω q.map} {s : ℝ}
    {u v w : List A} {m n j : ℕ} {W : Finset (List A)}

def penalty (u w : List A) (a : A) := (freq u a - freq w a)^2 * u.length

theorem penalty_nonneg (u w : List A) (a : A) : 0 ≤ penalty u w a := by
  unfold penalty
  positivity

theorem penalty_eq (u v : List A) (a : A) :
    penalty u (u++v) a + penalty v (u++v) a =
      freq u a * u.count a + freq v a * v.count a -
        freq (u++v) a * (u++v).count a := by
  let w := u++v
  have z := identity w a (freq w a)
  rw [sub_self,zero_pow (by decide : 2 ≠ 0),zero_mul] at z
  rw [penalty,penalty,← identity,← identity]
  change freq u a * u.count a - 2*freq w a * u.count a + freq w a^2*u.length +
    (freq v a * v.count a - 2*freq w a * v.count a + freq w a^2*v.length) = _
  simp only [w,List.count_append,List.length_append,Nat.cast_add] at z ⊢
  linear_combination z

theorem penalty_big {a : A} {ε : ℝ} (pos : 0 < ε) (len : u.length ≤ w.length)
    (bad : ε * w.length < |(u.count a:ℝ) - freq w a * u.length|) :
    ε^2 * w.length ≤ penalty u w a := by
  rw [←hits u a,←sub_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) u.length)] at bad
  have gap : ε ≤ |freq u a - freq w a| := by
    by_contra! h
    exact bad.not_ge (mul_le_mul h.le (by exact_mod_cast len) (by positivity) pos.le)
  have big := mul_le_mul gap bad.le (by positivity) (abs_nonneg _)
  rwa [←mul_assoc,←mul_assoc,←sq,←sq,sq_abs] at big

theorem gap [Fintype A] {a : A} {ε : ℝ} (pos : 0 < ε)
    (bad : ε * (u++v).length < |(u.count a:ℝ) - freq (u++v) a * u.length|) :
    ε^2 * (u++v).length ≤ energy u + energy v - energy (u++v) := by
  unfold energy
  rw [←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
  refine le_trans ?_ (Finset.single_le_sum (f := fun a =>
    freq u a * u.count a + freq v a * v.count a - freq (u++v) a * (u++v).count a)
    (s := Finset.univ) ?_ (Finset.mem_univ a))
  · dsimp only
    rw [← penalty_eq]
    exact le_add_of_le_of_nonneg (penalty_big pos (by simp) bad) (penalty_nonneg _ _ _)
  intro i _
  dsimp only
  rw [← penalty_eq]
  exact add_nonneg (penalty_nonneg _ _ _) (penalty_nonneg _ _ _)

end Balance

end CutOverlaps.History.Sets.Guard
