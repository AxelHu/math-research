module
public import Splitting.Defect

/-!
# Solving one new diagonal without disturbing earlier ones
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

/-- Every diagonal equation can be solved. The exceptional one-step type
uses the exact head, and a potential two-step problem is preempted by
the two forced zero rules. -/
theorem solve {e : ℕ} (s : Partial P Q ρ X Y Z n A B) (hz : Head P Q Z)
    (hZ : ∀ i j, exceptional P Q i j → defect P Q Z Z i j = 0)
    (g : Graded P Q ρ.π e X Y) (hn : 0 < n) (he : n < e)
    (i : I) (j : J) (hd : Q.h j = P.h i + n) :
    ∃ a b : R, ρ.π a = X i j ∧ ρ.π b = Y i j ∧
      ρ.p ^ (P.left i - Q.left j) ∣ a ∧ ρ.p ^ (P.right i - Q.right j) ∣ b ∧
      a - b = defect P Q A B i j ∧ (forceLeft P Q i j → a = 0) ∧
      (forceRight P Q i j → b = 0) := by
  have hr := s.residue g i j (by omega)
  have hx (hu : 0 < P.left i - Q.left j) : X i j = 0 := by
    by_contra hl
    have := g.left i j hl
    omega
  have hy (hv : 0 < P.right i - Q.right j) : Y i j = 0 := by
    by_contra hl
    have := g.right i j hl
    omega
  have dvd₁ (hu : 0 < P.left i - Q.left j) (hv : 0 < P.right i - Q.right j) :
      ρ.p ∣ defect P Q A B i j := by
    rw [← ρ.ker, hr, hx hu, hy hv, sub_zero]
  have ha : P.left i - Q.left j = P.a i - Q.a j - n := by
    unfold System.left
    omega
  have hb : P.right i - Q.right j = P.b i - Q.b j - n := by
    unfold System.right
    omega
  have hab : P.left i - Q.right j = P.a i - Q.b j - n := by
    unfold System.left System.right
    omega
  have hv (h1 : n = 1) (h2 : Q.b j + 1 < P.a i) : defect P Q A B i j = 0 :=
    s.vanish_one hz i j (by omega) (by unfold System.left System.right; omega)
  refine entry_lift ρ _ _ _ _ _ _ _ hr hx hy ?_ ?_ ?_ ?_
  · let r := min (P.left i - Q.left j) (P.right i - Q.right j)
    change ρ.p ^ r ∣ _
    by_cases hh : r ≤ P.left i - Q.right j
    · exact (pow_dvd_pow ρ.p hh).trans (s.automatic i j hd)
    by_cases hr1 : r ≤ 1
    · have hr' : r = 1 := by omega
      rw [hr', pow_one]
      exact dvd₁ (by unfold r at hh; omega) (by unfold r at hh; omega)
    have hg : max 1 (P.a i - Q.b j - n) <
        min (P.a i - Q.a j - n) (P.b i - Q.b j - n) := by
      unfold r at hr1 hh
      omega
    have hzero : defect P Q A B i j = 0 := by
      rcases exceptional_types (P.ab i) (P.bound i) (Q.ab j) (Q.bound j) hn hg with
        h | ⟨h1,h2,h3,h4,h5⟩ | ⟨h1,h2,h3,h4,h5⟩
      · exact hv h.1 h.2
      · exact (s.at_one i j (by omega)).trans (hZ i j ⟨⟨h2,h3⟩,⟨h4,h5⟩,by omega⟩)
      · exact s.vanish_two hz i j (by omega) (by omega) ⟨h2,h3⟩ ⟨h4,h5⟩
    rw [hzero]
    exact dvd_zero _
  · rintro ⟨h1,⟨h2,h3⟩,h4⟩
    refine ⟨by omega, ?_⟩
    by_cases h : Q.b j ≤ 2
    · rw [hv (by omega) (by omega)]
      exact dvd_zero _
    by_cases heq : P.right i - Q.right j = 0
    · simp [heq]
    rw [show P.right i - Q.right j = 1 by omega, pow_one]
    exact dvd₁ (by omega) (by omega)
  · rintro ⟨h1,⟨h2,h3⟩,h4⟩
    refine ⟨by omega, ?_⟩
    by_cases h : 3 ≤ P.a i
    · rw [hv (by omega) (by omega)]
      exact dvd_zero _
    by_cases heq : P.left i - Q.left j = 0
    · simp [heq]
    rw [show P.left i - Q.left j = 1 by omega, pow_one]
    exact dvd₁ (by omega) (by omega)
  · rintro ⟨h1,⟨h2,h3⟩,_⟩ ⟨_,⟨h4,h5⟩,_⟩
    exact hv (by omega) (by omega)

end Partial

end Lift

end
end PhasePrices.Splitting
