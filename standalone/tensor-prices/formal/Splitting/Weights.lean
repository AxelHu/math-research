module
public import Mathlib.Tactic.Ring
public import Splitting.Extend

/-!
# Lifting every graded map for two exponent flags through precision five
-/

@[expose] public section

namespace PhasePrices.Splitting
noncomputable section


namespace Lift
open Matrix Finset

variable {I J R k : Type*} [CommRing R] [CommRing k]
variable [Fintype I] [Fintype J] {P : System I R} {Q : System J R}
  {ρ : Reduction R k} {X Y : Matrix I J k} {Z A B : Matrix I J R} {n : ℕ}

theorem lift_all (ρ : Reduction R k) (hp : P.SplitSpecial) (hq : Q.SplitSpecial)
    {e : ℕ} (he : 2 ≤ e) (g : Graded P Q ρ.π e X Y) :
    ∃ Z A B : Matrix I J R, Partial P Q ρ X Y Z e A B := by
  obtain ⟨Z,hres,hz,hZ⟩ := integral_head P Q ρ hp hq (headPart P Q X)
    (g.head (by omega)) (g.head_commutes he)
  have step (n : ℕ) (hn : 0 < n) (hle : n ≤ e) :
      ∃ A B : Matrix I J R, Partial P Q ρ X Y Z n A B := by
    induction n with
    | zero => omega
    | succ m ih =>
      by_cases hm : m = 0
      · subst m
        exact initial ρ (by omega) g hz hres
      obtain ⟨A,B,s⟩ := ih (by omega) (by omega)
      exact s.extend hz hZ g (by omega) (by omega)
  exact ⟨Z, step e (by omega) le_rfl⟩

variable (P Q)

/-- Put back the powers of the uniformizer removed in the graded description. -/
def weighted (p : R) (C : Matrix I J R) : Matrix I J R :=
  Matrix.of fun i j => p ^ (Q.h j - P.h i) * C i j

variable {P Q}

omit [Fintype I] in
theorem weighted_mul {K : Type*} (S : System K R) (p : R)
    {A : Matrix I J R} {B : Matrix J K R} (ha : Down P Q A) (hb : Down Q S B) :
    weighted P Q p A * weighted Q S p B = weighted P S p (A * B) := by
  ext i j
  simp only [weighted, Matrix.mul_apply, Matrix.of_apply, Finset.mul_sum]
  apply sum_congr rfl
  intro m _
  by_cases h₁ : A i m = 0
  · simp [h₁]
  by_cases h₂ : B m j = 0
  · simp [h₂]
  have h₃ := ha i m h₁
  have h₄ := hb m j h₂
  have h : S.h j - P.h i = (Q.h m - P.h i) + (S.h j - Q.h m) := by omega
  rw [h,pow_add]
  ac_rfl

variable [DecidableEq I] [DecidableEq J]

def System.transition (S : System I R) (p : R) : Matrix I I R :=
  1 + weighted S S p S.L

theorem weighted_defect (p : R) (ha : Down P Q A) (hb : Down P Q B) (i : I) (j : J) :
    (weighted P Q p A * Q.transition p - P.transition p * weighted P Q p B) i j =
      p ^ (Q.h j - P.h i) * (A i j - B i j - defect P Q A B i j) := by
  have da : Down P P P.L := fun a b h => (P.strict a b h).le
  have db : Down Q Q Q.L := fun a b h => (Q.strict a b h).le
  rw [System.transition, System.transition, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
    Matrix.one_mul, weighted_mul Q p ha db, weighted_mul Q p da hb]
  simp only [weighted, defect, Matrix.sub_apply, Matrix.add_apply, Matrix.of_apply]
  ring

end Lift

end
end PhasePrices.Splitting
