module
public import Splitting.Solve

/-!
# Extension across all height differences
-/

@[expose] public section

namespace PhasePrices.Splitting
noncomputable section


namespace Lift
open Matrix Finset

variable {I J R k : Type*} [CommRing R] [CommRing k]
variable [Fintype I] [Fintype J] {P : System I R} {Q : System J R}
  {ρ : Reduction R k} {X Y : Matrix I J k} {Z A B : Matrix I J R} {n : ℕ}

/-- The strict transition matrices only inspect earlier height drops. -/
lemma defect_congr {C D : Matrix I J R}
    (hA : ∀ i j, Q.h j < P.h i + n → C i j = A i j)
    (hB : ∀ i j, Q.h j < P.h i + n → D i j = B i j)
    (i : I) (j : J) (h : Q.h j ≤ P.h i + n) :
    defect P Q C D i j = defect P Q A B i j := by
  simp only [defect, Matrix.sub_apply, Matrix.mul_apply]
  congr 1
  · apply sum_congr rfl
    intro m _
    by_cases hm : P.L i m = 0
    · simp [hm]
    have := P.strict i m hm
    rw [hB m j (by omega)]
  · apply sum_congr rfl
    intro m _
    by_cases hm : Q.L m j = 0
    · simp [hm]
    have := Q.strict m j hm
    rw [hA i m (by omega)]

set_option maxHeartbeats 800000 in
theorem Partial.extend {e : ℕ} (s : Partial P Q ρ X Y Z n A B) (hz : Head P Q Z)
    (hZ : ∀ i j, exceptional P Q i j → defect P Q Z Z i j = 0)
    (g : Graded P Q ρ.π e X Y) (hn : 0 < n) (he : n < e) :
    ∃ C D : Matrix I J R, Partial P Q ρ X Y Z (n+1) C D := by
  classical
  have choose_entry (i : I) (j : J) :
      ∃ a b : R, (Q.h j ≠ P.h i + n → a = A i j ∧ b = B i j) ∧
        (Q.h j = P.h i + n →
          ρ.π a = X i j ∧ ρ.π b = Y i j ∧
          ρ.p ^ (P.left i - Q.left j) ∣ a ∧ ρ.p ^ (P.right i - Q.right j) ∣ b ∧
          a - b = defect P Q A B i j ∧ (forceLeft P Q i j → a = 0) ∧
          (forceRight P Q i j → b = 0)) := by
    by_cases hh : Q.h j = P.h i + n
    · obtain ⟨a,b,hab⟩ := s.solve hz hZ g hn he i j hh
      exact ⟨a,b,fun hc => (hc hh).elim, fun _ => hab⟩
    · exact ⟨_, _, fun _ => ⟨rfl,rfl⟩,fun hc => (hh hc).elim⟩
  choose a b hab using choose_entry
  let C := Matrix.of a
  let D := Matrix.of b
  have hA (i : I) (j : J) (h : Q.h j < P.h i + n) : C i j = A i j :=
    ((hab i j).1 h.ne).1
  have hB (i : I) (j : J) (h : Q.h j < P.h i + n) : D i j = B i j :=
    ((hab i j).1 h.ne).2
  refine ⟨C,D,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · ext i j
    by_cases hh : Q.h j = P.h i + n
    · exact ((hab i j).2 hh).1
    change ρ.π (a i j) = X i j
    rw [((hab i j).1 hh).1]
    exact congrArg (fun U => U i j) s.redA
  · ext i j
    by_cases hh : Q.h j = P.h i + n
    · exact ((hab i j).2 hh).2.1
    change ρ.π (b i j) = Y i j
    rw [((hab i j).1 hh).2]
    exact congrArg (fun U => U i j) s.redB
  · intro i j h
    by_contra hle
    rw [hA _ _ (by omega)] at h
    exact hle (s.downA _ _ h)
  · intro i j h
    by_contra hle
    rw [hB _ _ (by omega)] at h
    exact hle (s.downB _ _ h)
  · rw [← s.headA]
    ext i j
    simp only [headPart, Matrix.of_apply]
    split
    · exact hA _ _ (by omega)
    · rfl
  · rw [← s.headB]
    ext i j
    simp only [headPart, Matrix.of_apply]
    split
    · exact hB _ _ (by omega)
    · rfl
  · intro i j h
    by_cases hh : Q.h j = P.h i + n
    · exact ((hab i j).2 hh).2.2.1
    rw [hA _ _ (by omega)]
    exact s.left _ _ (by omega)
  · intro i j h
    by_cases hh : Q.h j = P.h i + n
    · exact ((hab i j).2 hh).2.2.2.1
    rw [hB _ _ (by omega)]
    exact s.right _ _ (by omega)
  · intro i j h
    by_cases hh : Q.h j = P.h i + n
    · exact ((hab i j).2 hh).2.2.2.2.2.1
    rw [hA _ _ (by omega)]
    exact s.zeroA _ _ (by omega)
  · intro i j h
    by_cases hh : Q.h j = P.h i + n
    · exact ((hab i j).2 hh).2.2.2.2.2.2
    rw [hB _ _ (by omega)]
    exact s.zeroB _ _ (by omega)
  · intro i j h
    rw [defect_congr hA hB i j (by omega)]
    by_cases hh : Q.h j = P.h i + n
    · exact ((hab i j).2 hh).2.2.2.2.1
    rw [hA _ _ (by omega), hB _ _ (by omega)]
    exact s.compatible _ _ (by omega)

end Lift

end
end PhasePrices.Splitting
