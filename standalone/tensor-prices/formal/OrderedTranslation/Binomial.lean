module

public import OrderedTranslation.Projected

@[expose] public section

/-!
# From products of evaluations to binomial factors

Pascal's multiplicative recurrence is an exact identity on powers,
even before reduction. Only the inverse of an index below p needs the
exponent bound on a central layer.
-/

namespace OrderedPhases.Translation

variable {X : Type*} [AddGroup X] {p : ℕ} {F : Functions X p} {r : ℕ}

def byMonomial (F : Functions X p) (xs : List X) : Functions X p :=
  fun ℓ => F ℓ ^ monomial xs ℓ

def byChoose (F : Functions X p) (x : X) (xs : List X) (i : ℕ) : Functions X p :=
  fun ℓ => F ℓ ^ ((ℓ x).val.choose i * monomial xs ℓ)

theorem choose_balance (n i : ℕ) :
    n.choose (i+1)*(i+1) + n.choose i*i = n.choose i*n := by
  rw [Nat.choose_succ_right_eq]
  by_cases h : i ≤ n
  · rw [← Nat.mul_add,Nat.sub_add_cancel h]
  rw [Nat.choose_eq_zero_of_lt (by omega : n < i)]
  simp

theorem byChoose_succ (x : X) (xs : List X) (i : ℕ) :
    byChoose F x xs (i+1) ^ (i+1) * byChoose F x xs i ^ i =
      byChoose F x (x::xs) i := by
  funext ℓ
  rw [Pi.mul_apply,Pi.pow_apply,Pi.pow_apply]
  unfold byChoose
  rw [← pow_mul,← pow_mul,← pow_add,monomial_cons,Pi.mul_apply,coordinate,
    Nat.mul_right_comm _ _ (i+1), Nat.mul_right_comm _ _ i, ← Nat.add_mul,
    choose_balance, Nat.mul_assoc]

variable [Fact p.Prime]

theorem projected_root (h : Deep r F) {i : ℕ} (hi : 0 < i) (hs : i < p)
    (hp : F ^ i ∈ Projected X p r) : F ∈ Projected X p r := by
  have hn : (i : ZMod p) ≠ 0 := by
    intro he
    have h₀ := congrArg ZMod.val he
    rw [ZMod.val_natCast_of_lt hs,ZMod.val_zero] at h₀
    omega
  let a := ((i : ZMod p)⁻¹).val
  apply projected_congr ((Projected X p r).pow_mem hp a)
  intro ℓ
  rw [Pi.pow_apply,Pi.pow_apply,← pow_mul]
  simpa only [pow_one] using exponent_congr (h ℓ) (a := 1) (b := i*a) (by
    simp [a,hn])

theorem projected_choose (h : Deep r F) (x : X) (xs : List X) (i : ℕ)
    (hi : 0 < i) (hs : i < p)
    (hw : ∀ ys : List X, ys ≠ [] → ys.length ≤ xs.length + i →
      byMonomial F ys ∈ Projected X p r) :
    byChoose F x xs i ∈ Projected X p r := by
  induction i,hi using Nat.le_induction generalizing xs with
  | base =>
    have he : byChoose F x xs 1 = byMonomial F (x::xs) := by
      funext ℓ
      simp [byChoose,byMonomial,monomial_cons,coordinate]
    rw [he]
    exact hw _ (by simp) (by simp)
  | succ i hi ih =>
    apply projected_root (i := i+1) _ (by omega) hs
    · have h₁ := ih xs (by omega) (fun ys hy hl => hw ys hy (by omega))
      have h₂ := ih (x::xs) (by omega) (fun ys hy hl =>
        hw ys hy (by simp only [List.length_cons] at hl; omega))
      apply ((Projected X p r).mul_mem_cancel_right
        ((Projected X p r).pow_mem h₁ i)).mp
      rw [byChoose_succ]
      exact h₂
    exact fun ℓ => Subgroup.pow_mem _ (h ℓ) _

end OrderedPhases.Translation
