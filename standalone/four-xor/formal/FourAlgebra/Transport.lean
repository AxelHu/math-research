module

public import FourAlgebra.Image

@[expose] public section

/-!
# Three near-commuting binary matrices from one mixed-order commutator
-/

namespace FourAlgebra

open Matrix

variable {n : ℕ}

/-- The three edges incident with the first site use identity transport. -/
def Framed (U : Site → Site → Mat n) : Prop :=
  ∀ j, (0 : Site) < j → binary (U 0 j) = 1

def HardTriple (H A B C : Bin n) : Prop :=
  ∀ X : Bin n, Xᵀ * H + H * X = H →
    ¬ ((X*A-A*X).rank ≤ n/32 ∧ (X*B-B*X).rank ≤ n/32 ∧
      (X*C-C*X).rank ≤ n/32)

private theorem rank_add (X Y : Bin n) : (X + Y).rank ≤ X.rank + Y.rank := by
  have h : LinearMap.range (X + Y).mulVecLin ≤
      LinearMap.range X.mulVecLin ⊔ LinearMap.range Y.mulVecLin := by
    rintro _ ⟨v, rfl⟩
    exact Submodule.mem_sup.mpr ⟨X *ᵥ v, ⟨v, rfl⟩, Y *ᵥ v, ⟨v, rfl⟩,
      (Matrix.add_mulVec _ _ _).symm⟩
  simp only [← Matrix.finrank_range_mulVecLin]
  apply (Submodule.finrank_mono h).trans
  have he := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range X.mulVecLin) (LinearMap.range Y.mulVecLin)
  exact (Nat.le_add_right _ _).trans_eq he

private theorem rank_chain (X Y Z : Bin n) :
    (X-Z).rank ≤ (X-Y).rank + (Y-Z).rank := by
  simpa only [sub_add_sub_cancel] using rank_add (X-Y) (Y-Z)

private theorem rank_reverse (X Y : Bin n) : (Y-X).rank ≤ (X-Y).rank := by
  have he : Y-X = (-1 : Bin n) * (X-Y) := by simp
  rw [he]
  exact Matrix.rank_mul_le_right _ _

theorem transport_rank {X Y Z A : Bin n} {t : ℕ}
    (hy : (X-Y).rank ≤ 2*t) (hz : (X-Z).rank ≤ 2*t)
    (ha : (Y*A-A*Z).rank ≤ 2*t) : (X*A-A*X).rank ≤ 6*t := by
  have h₁ : (X*A-Y*A).rank ≤ 2*t := by
    rw [← Matrix.sub_mul]
    exact (Matrix.rank_mul_le_left _ _).trans hy
  have h₂ : (A*Z-A*X).rank ≤ 2*t := by
    rw [← Matrix.mul_sub]
    exact (Matrix.rank_mul_le_right _ _).trans ((rank_reverse _ _).trans hz)
  have h₃ := rank_chain (X*A) (Y*A) (A*X)
  have h₄ := rank_chain (Y*A) (A*Z) (A*X)
  omega

variable {T M : System n} {U : Site → Site → Mat n}
variable {f g : Operator n} {H : Mat n} {t : ℕ}

theorem edge_rank (hf : Represents T f) (hg : Represents M g) (hm : Shape U M)
    (ht : Limited (f.comp g - g.comp f) t) {i j : Site} (hij : i < j) :
    (extract T i * binary (U i j) - binary (U i j) * extract T j).rank ≤ 2*t := by
  obtain ⟨Z, hZ⟩ := leading hf.compatible hm hij
  have h := leading_rank (hf.comm hg) ht (depth_lt i j hij) hZ
  rw [binary_sub, binary_mul, binary_mul] at h
  exact h

theorem commutator_rank (hf : Represents T f) (hg : Represents M g)
    (hm : Shape U M) (hu : Framed U)
    (ht : Limited (f.comp g - g.comp f) t)
    {i j : Site} (hi : 0 < i) (hij : i < j) :
    (extract T 0 * binary (U i j) - binary (U i j) * extract T 0).rank ≤ 6*t := by
  have h₁ := edge_rank hf hg hm ht hi
  have hj := lt_trans hi hij
  have h₂ := edge_rank hf hg hm ht hj
  rw [hu i hi, Matrix.mul_one, Matrix.one_mul] at h₁
  rw [hu j hj, Matrix.mul_one, Matrix.one_mul] at h₂
  exact transport_rank h₁ h₂ (edge_rank hf hg hm ht hij)

/-- Quantitative interface for the independent random matrix count.
The command lifting a binary triple to integer matrices is separate. -/
theorem obstruct (hf : Represents T f) (hg : Represents M g)
    (hs : SymplecticDiagonal H T) (hm : Shape U M) (hu : Framed U)
    (hh : HardTriple (binary H) (binary (U 1 2)) (binary (U 1 3)) (binary (U 2 3)))
    (ht : 6*t ≤ n/32) : ¬ Limited (f.comp g - g.comp f) t := by
  intro h
  apply hh (extract T 0) (extract_adjoint hs 0)
  exact ⟨(commutator_rank hf hg hm hu h (i := 1) (j := 2) (by decide) (by decide)).trans ht,
    (commutator_rank hf hg hm hu h (i := 1) (j := 3) (by decide) (by decide)).trans ht,
    (commutator_rank hf hg hm hu h (i := 2) (j := 3) (by decide) (by decide)).trans ht⟩

end FourAlgebra
