module
public import Splitting.IntegralHead
public import Splitting.EntryLift

/-!
# Starting the induction on the height difference
-/

@[expose] public section

namespace PhasePrices.Splitting
noncomputable section


namespace Lift
open Matrix Finset

variable {I J R k : Type*} [CommRing R] [CommRing k]
variable (P : System I R) (Q : System J R) (ρ : Reduction R k)

def forceLeft (i : I) (j : J) :=
  Q.h j = P.h i + 1 ∧ P.kind 4 5 i ∧ Q.a j ≤ 2

def forceRight (i : I) (j : J) :=
  Q.h j = P.h i + 1 ∧ Q.kind 0 1 j ∧ 3 ≤ P.b i

variable [Fintype I] [Fintype J]

/-- A solved initial segment of height drops. The diagonal and the residue
matrices are fixed throughout the induction. -/
structure Partial (X Y : Matrix I J k) (Z : Matrix I J R) (n : ℕ)
    (A B : Matrix I J R) : Prop where
  redA : A.map ρ.π = X
  redB : B.map ρ.π = Y
  downA : Down P Q A
  downB : Down P Q B
  headA : headPart P Q A = Z
  headB : headPart P Q B = Z
  left : ∀ i j, Q.h j < P.h i + n → ρ.p ^ (P.left i - Q.left j) ∣ A i j
  right : ∀ i j, Q.h j < P.h i + n → ρ.p ^ (P.right i - Q.right j) ∣ B i j
  zeroA : ∀ i j, Q.h j < P.h i + n → forceLeft P Q i j → A i j = 0
  zeroB : ∀ i j, Q.h j < P.h i + n → forceRight P Q i j → B i j = 0
  compatible : ∀ i j, Q.h j < P.h i + n → A i j - B i j = defect P Q A B i j

variable {P Q ρ} {X Y : Matrix I J k} {Z A B : Matrix I J R} {n : ℕ}

omit [Fintype I] [Fintype J] in
theorem low_value (A : Matrix I J R) (h : Down P Q A)
    (hZ : headPart P Q A = Z) (i : I) (j : J) (hle : Q.h j ≤ P.h i) :
    A i j = Z i j := by
  rw [← hZ, headPart, Matrix.of_apply]
  split
  · rfl
  · by_contra hh
    have := h _ _ hh
    omega

omit [Fintype I] [Fintype J] in
/-- Lift values away from the diagonal using an arbitrary section that
preserves zero. On the diagonal the specified entries are exact. -/
lemma init_single (ρ : Reduction R k) (h : Down P Q X) (hz : Head P Q Z)
    (hres : Z.map ρ.π = headPart P Q X) :
    ∃ A : Matrix I J R, A.map ρ.π = X ∧ Down P Q A ∧ headPart P Q A = Z := by
  obtain ⟨f,hf,h0⟩ := ρ.lift_zero
  let A := Matrix.of fun i j => if P.h i = Q.h j then Z i j else f (X i j)
  refine ⟨A, ?_, ?_, ?_⟩
  · ext i j
    simp only [Matrix.map_apply, A, Matrix.of_apply]
    split
    · rename_i hh
      have eq := congrArg (fun U => U i j) hres
      simpa [headPart, hh] using eq
    · exact hf _
  · intro i j hn
    simp only [A, Matrix.of_apply] at hn
    split at hn
    · omega
    · apply h
      intro he
      apply hn
      rw [he, h0]
  · ext i j
    simp only [headPart, Matrix.of_apply, A]
    split
    · rfl
    · rename_i hh
      symm
      by_contra hne
      exact hh (hz i j hne).1

lemma initial (ρ : Reduction R k) {e : ℕ} (he : 0 < e) (g : Graded P Q ρ.π e X Y)
    (hz : Head P Q Z) (hres : Z.map ρ.π = headPart P Q X) :
    ∃ A B : Matrix I J R, Partial P Q ρ X Y Z 1 A B := by
  obtain ⟨A,hA,dA,aZ⟩ := init_single ρ g.downX hz hres
  obtain ⟨B,hB,dB,bZ⟩ := init_single ρ g.downY hz (hres.trans (g.head_eq he))
  refine ⟨A, B, hA, hB, dA, dB, aZ, bZ, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hh
    rw [low_value A dA aZ _ _ (by omega)]
    by_cases h : Z i j = 0
    · simp [h]
    obtain ⟨_, ha, _⟩ := hz _ _ h
    have hl : P.left i ≤ Q.left j := by
      have := (hz _ _ h).1
      unfold System.left
      omega
    simp [Nat.sub_eq_zero_of_le hl]
  · intro i j hh
    rw [low_value B dB bZ _ _ (by omega)]
    by_cases h : Z i j = 0
    · simp [h]
    obtain ⟨ht, _, hb⟩ := hz _ _ h
    have hr : P.right i ≤ Q.right j := by unfold System.right; omega
    simp [Nat.sub_eq_zero_of_le hr]
  · intro i j hh h
    have := h.1
    omega
  · intro i j hh h
    have := h.1
    omega
  · intro i j hh
    rw [low_value A dA aZ _ _ (by omega), low_value B dB bZ _ _ (by omega), sub_self]
    exact (down_vanish P Q (RingHom.id R) dA dB (i:=i) (j:=j) (by omega)).symm

end Lift

end
end PhasePrices.Splitting
