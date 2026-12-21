import CutOverlaps.BookObstruction

/-! Average the profiles of a short covering list.
Unused entries are filled with zeros. -/

noncomputable section
open Finset
namespace CutOverlaps.Dictionary

structure Mask (n : ℕ) where
  weight : ℤ → ℝ
  nn : ∀ h, 0 ≤ weight h
  one : ∀ h, weight h ≤ 1
  total : ∀ T : Finset ℤ, ∑ h ∈ T, weight h ≤ n

namespace Scale

variable {E I : Type*} [AddCommMonoid E] [Fintype I] {g : Gauge E}
    {B ε : ℝ} {k n : ℕ} {v : I → E} (s : Scale g B ε)

def norm := (s.m:ℝ)*s.W

theorem norm_one : 1 ≤ s.norm :=
  one_le_mul_of_one_le_of_one_le (by exact_mod_cast (show 1 ≤ s.m from s.pos)) s.one

theorem norm_pos : 0 < s.norm := zero_lt_one.trans_le s.norm_one

theorem total {x : Fin k → Entry E} (size : (Fintype.card I:ℝ) ≤ B*n)
    (short : k < s.m) (ok : ∀ i, s.Eligible v n (x i)) (T : Finset ℤ) :
    ∑ h ∈ T, ((∑ i, g.d (x i).law h)/s.norm) ≤ n := by
  rw [←sum_div,sum_comm,div_le_iff₀ s.norm_pos]
  have each (i) : ∑ h ∈ T, g.d (x i).law h ≤ s.W*n :=
    (g.mass _ (ok i).2.1 _).trans (s.budget size (ok i).1)
  refine (sum_le_sum fun i _ => each i).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have nn := mul_nonneg (zero_le_one.trans s.one) (Nat.cast_nonneg (α := ℝ) n)
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr short.le) nn).trans_eq
    (by unfold norm; ring)

def mixture (size : (Fintype.card I:ℝ) ≤ B*n) (short : k < s.m)
    (x : Fin k → Entry E) (ok : ∀ i, s.Eligible v n (x i)) : Mask n where
  weight h := (∑ i, g.d (x i).law h)/s.norm
  nn _ := div_nonneg (sum_nonneg fun i _ => g.nn _ (ok i).2.1 _) s.norm_pos.le
  one h := by
    rw [div_le_one s.norm_pos]
    refine (sum_le_sum fun i _ => g.height _ (ok i).2.1 h).trans ?_
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact mul_le_mul (Nat.cast_le.mpr short.le)
      (le_mul_of_one_le_right (zero_le_one.trans g.large) s.big)
      (zero_le_one.trans g.large) (Nat.cast_nonneg _)
  total T := s.total size short ok T

theorem captures (size : (Fintype.card I:ℝ) ≤ B*n) (short : k < s.m)
    (x : Fin k → Entry E) (ok : ∀ i, s.Eligible v n (x i)) (A : Finset ℤ)
    (i : Fin k) :
    g.spend (x i).law A ≤ (∑ h ∈ A, (s.mixture size short x ok).weight h)*s.norm := by
  change _ ≤ (∑ h ∈ A, (∑ j, g.d (x j).law h)/s.norm)*s.norm
  rw [←sum_div,div_mul_cancel₀ _ s.norm_pos.ne',sum_comm]
  exact single_le_sum (f := fun j => ∑ h ∈ A, g.d (x j).law h)
    (fun j _ => sum_nonneg fun _ _ => g.nn _ (ok j).2.1 _) (mem_univ i)

end Scale
end CutOverlaps.Dictionary
