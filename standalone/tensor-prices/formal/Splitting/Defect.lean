module
public import Splitting.InitialLift

/-!
# Automatic divisibility and the two forced vanishing steps
-/

@[expose] public section

namespace PhasePrices.Splitting
noncomputable section


namespace Lift
open Matrix Finset

variable {I J R k : Type*} [CommRing R] [CommRing k]
variable [Fintype I] [Fintype J] {P : System I R} {Q : System J R}
  {ρ : Reduction R k} {X Y : Matrix I J k} {Z A B : Matrix I J R} {n : ℕ}

namespace Partial

lemma residue {e : ℕ} (s : Partial P Q ρ X Y Z n A B)
    (g : Graded P Q ρ.π e X Y) (i : I) (j : J) (he : Q.h j < P.h i + e) :
    ρ.π (defect P Q A B i j) = X i j - Y i j := by
  rw [g.compatible i j he]
  change (defect P Q A B).map ρ.π i j = _
  rw [defect, Matrix.map_sub _ (map_sub ρ.π), Matrix.map_mul, Matrix.map_mul, s.redA, s.redB]

lemma automatic (s : Partial P Q ρ X Y Z n A B)
    (i : I) (j : J) (hn : Q.h j = P.h i + n) :
    ρ.p ^ (P.left i - Q.right j) ∣ defect P Q A B i j := by
  rw [defect, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
  apply dvd_sub
  · apply dvd_sum
    intro m _
    by_cases hl : P.L i m = 0
    · simp [hl]
    have h₁ := P.strict i m hl
    have h₂ : P.left i ≤ P.right m := P.inc i m hl
    apply dvd_mul_of_dvd_right
    exact (pow_dvd_pow ρ.p (by omega : P.left i - Q.right j ≤ P.right m - Q.right j)).trans
      (s.right m j (by omega))
  · apply dvd_sum
    intro m _
    by_cases hl : Q.L m j = 0
    · simp [hl]
    have h₁ := Q.strict m j hl
    have h₂ : Q.left m ≤ Q.right j := Q.inc m j hl
    apply dvd_mul_of_dvd_left
    exact (pow_dvd_pow ρ.p (by omega : P.left i - Q.right j ≤ P.left i - Q.left m)).trans
      (s.left i m (by omega))

lemma at_one (s : Partial P Q ρ X Y Z n A B) (i : I) (j : J)
    (h : Q.h j = P.h i + 1) :
    defect P Q A B i j = defect P Q Z Z i j := by
  have eq := down_head P Q (RingHom.id R) s.downA s.downB h
  rw [s.headA,s.headB] at eq
  exact eq

lemma vanish_one (s : Partial P Q ρ X Y Z n A B) (hz : Head P Q Z)
    (i : I) (j : J) (h : Q.h j = P.h i + 1) (hle : Q.right j < P.left i) :
    defect P Q A B i j = 0 := by
  rw [s.at_one i j h, defect, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
  apply sub_eq_zero.mpr
  refine (sum_eq_zero ?_).trans (sum_eq_zero ?_).symm
  · intro m _
    by_cases hm : Z m j = 0
    · simp [hm]
    obtain ⟨ht,_,hb⟩ := hz m j hm
    by_cases hl : P.L i m = 0
    · simp [hl]
    have := P.inc i m hl
    unfold System.left System.right at hle
    omega
  · intro m _
    by_cases hm : Z i m = 0
    · simp [hm]
    obtain ⟨ht,ha,_⟩ := hz i m hm
    by_cases hl : Q.L m j = 0
    · simp [hl]
    have := Q.inc m j hl
    unfold System.left System.right at hle
    omega

lemma vanish_two (s : Partial P Q ρ X Y Z n A B) (hz : Head P Q Z)
    (i : I) (j : J) (hn : 2 ≤ n) (h : Q.h j = P.h i + 2)
    (hi : P.kind 4 5 i) (hj : Q.kind 0 1 j) :
    defect P Q A B i j = 0 := by
  rw [defect, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
  apply sub_eq_zero.mpr
  refine (sum_eq_zero ?_).trans (sum_eq_zero ?_).symm
  · intro m _
    by_cases hl : P.L i m = 0
    · simp [hl]
    have h₁ := P.strict i m hl
    have h₂ := P.inc i m hl
    have hai := hi.1
    by_cases hm : B m j = 0
    · simp [hm]
    have hd := s.downB _ _ hm
    by_cases heq : P.h m = Q.h j
    · rw [low_value B s.downB s.headB _ _ heq.ge] at hm
      have := (hz m j hm).2.2
      have := hj.2
      omega
    have hf : forceRight P Q m j := ⟨by omega, hj, by omega⟩
    exact (hm (s.zeroB m j (by omega) hf)).elim
  · intro m _
    by_cases hl : Q.L m j = 0
    · simp [hl]
    have h₁ := Q.strict m j hl
    have h₂ := Q.inc m j hl
    have hbj := hj.2
    by_cases hm : A i m = 0
    · simp [hm]
    have hd := s.downA _ _ hm
    by_cases heq : P.h i = Q.h m
    · rw [low_value A s.downA s.headA _ _ heq.ge] at hm
      have := (hz i m hm).2.1
      have := hi.1
      omega
    have hf : forceLeft P Q i m := ⟨by omega, hi, by omega⟩
    exact (hm (s.zeroA i m (by omega) hf)).elim

end Partial

end Lift

end
end PhasePrices.Splitting
