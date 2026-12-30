module

public import OrderedTranslation.Steps
public import OrderedPhases.Average

@[expose] public section

/-!
# Additive Taylor expansion inside one central layer

All formulas use group multiplication. The only commutations needed
occur after projecting to the next quotient.
-/

namespace OrderedPhases.Translation

open Calculus

variable {X : Type*} [AddGroup X] {p : ℕ} {r b : ℕ}
  {F : Functions X p}

def del (v : Dual X p) : ℕ → Functions X p → Functions X p
  | 0, F => F
  | n+1, F => del v n (diff (addStep _) v F)

theorem del_subgroup {U : Subgroup (Ambient (ZMod p))}
    (h : ∀ ℓ, F ℓ ∈ U) (v : Dual X p) (i : ℕ) :
    ∀ ℓ, del v i F ℓ ∈ U := by
  induction i generalizing F with
  | zero => exact h
  | succ i ih =>
    exact ih (F := diff (addStep _) v F)
      (fun ℓ => U.mul_mem (h (v+ℓ)) (U.inv_mem (h ℓ)))

theorem del_weight (h : Weight (addStep _) b F) (v : Dual X p) (i : ℕ) :
    Weight (addStep _) (b+i) (del v i F) := by
  induction i generalizing b F with
  | zero => exact h
  | succ i ih =>
    rw [del, ← Nat.add_assoc, Nat.add_right_comm]
    exact ih (h.step v)

def series (F : Functions X p) (v z : Dual X p) (n : ℕ) :
    ℕ → Ambient (ZMod p)
  | 0 => 1
  | m+1 => series F v z n m * del v m F z ^ n.choose m

theorem series_deep (h : Deep r F) (v z : Dual X p) (n m : ℕ) :
    series F v z n m ∈ lowerCentralSeries _ r := by
  induction m with
  | zero => exact Subgroup.one_mem _
  | succ m ih =>
    exact Subgroup.mul_mem _ ih (Subgroup.pow_mem _ (del_subgroup h v m z) _)

theorem series_succ (h : Deep r F) (v z : Dual X p) (n m : ℕ) :
    trunc _ (r+1) (series (diff (addStep _) v F) v z n m) *
      trunc _ (r+1) (series F v z n (m+1)) =
      trunc _ (r+1) (series F v z (n+1) (m+1)) := by
  induction m with
  | zero =>
    simp [series]
    exact one_mul _
  | succ m ih =>
    let q := trunc (Ambient (ZMod p)) (r+1)
    let D := diff (addStep _) v F
    let a := del v (m+1) F z
    have he : Commute (q (a ^ n.choose m)) (q (series F v z n (m+1))) :=
      trunc_commute r (Subgroup.pow_mem _ (del_subgroup h v (m+1) z) _) _
    have hh : ∀ x y u w : Ambient (ZMod p),
        Commute (q y) (q u) →
        q (x*y) * q (u*w) = (q x*q u) * q (y*w) := by
      intro x y u w hc
      rw [map_mul,map_mul,map_mul,mul_assoc,← mul_assoc (q y),hc.eq,mul_assoc,mul_assoc]
    change q (series D v z n m * a ^ n.choose m) *
      q (series F v z n (m+1) * a ^ n.choose (m+1)) =
      q (series F v z (n+1) (m+1) * a ^ (n+1).choose (m+1))
    rw [hh _ _ _ _ he,← pow_add,← Nat.choose_succ_succ,← map_mul]
    rw [← map_mul] at ih
    change q (series D v z n m * series F v z n (m+1)) = _ at ih
    rw [map_mul q _ (_ ^ _), ih]

theorem series_eval (h : Deep r F) (v z : Dual X p) (n m : ℕ) (hn : n < m) :
    trunc _ (r+1) (series F v z n m) =
      trunc _ (r+1) (F (n • v + z)) := by
  induction n generalizing m F with
  | zero =>
    cases m with
    | zero => omega
    | succ m =>
      suffices series F v z 0 (m+1) = F z by simp [this]
      induction m with
      | zero => simp [series,del]
      | succ m ih => rw [series,Nat.choose_zero_succ,pow_zero,mul_one,ih (by omega)]
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      have hd : Deep r (diff (addStep _) v F) :=
        fun ℓ => Subgroup.mul_mem _ (h (v+ℓ)) (Subgroup.inv_mem _ (h ℓ))
      rw [← series_succ h, ih hd m (by omega), ih h (m+1) (by omega)]
      change trunc _ (r+1) (F (v+(n • v+z)) * (F (n • v+z))⁻¹) * _ = _
      rw [map_mul,map_inv,inv_mul_cancel_right,add_smul,one_smul]
      congr 2
      ac_rfl

end OrderedPhases.Translation
