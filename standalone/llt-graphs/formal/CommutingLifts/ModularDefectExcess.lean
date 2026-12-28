module
public import CommutingLifts.ModularDefectTrial

/-!
# Positive coefficients as concrete subquotients of middle fibers
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace ModularDefect

open Finset Module
open scoped Classical

open MvPolynomial Matrix Cumulants

theorem Switch.transport {K V I σ : Type*} [Field K] [Fintype I]
    {x y P : Pol σ K} {M L L' M₁ M₂ : Space σ K V} {z : σ → K}
    (S : Switch M L L' x y P) (he : M₁ = M ⊓ L) (hf : M₂ = M₁ ⊓ L')
    {a b c : I → ℕ} {F : Frame M a} {G : Frame M₁ b} {H : Frame M₂ c}
    (U : F.Between G x) (D : G.Between H y)
    (hx : eval z x = 0) (hy : eval z y = 0) (hp : eval z P ≠ 0) :
    Disjoint (LinearMap.range (fiber z U.up)) (LinearMap.range (fiber z D.down)) ∧
      LinearMap.range (fiber z U.up) ⊔ LinearMap.range (fiber z D.down) = ⊤ := by
  subst M₁ M₂
  exact ⟨S.disjoint U D hx hy hp, S.span U D hp⟩

namespace Board.Trial
variable {V L K : Type*} [LinearOrder V] [LinearOrder L] [Field K]
    [Fintype V] [Fintype L] {a b j : V} {W : Board V}
    (A : Stock V L) (S : Trial K W a b j)

theorem transverse [CharZero K] :
    Disjoint (S.firstStep A).up.range (S.lastStep A).back.range ∧
    (S.firstStep A).up.range ⊔ (S.lastStep A).back.range = ⊤ :=
  (S.tri.operator A K).transport (m_eq A S.tri) (h_eq A S.tri)
    (S.B A) (S.D A) (point_x K a b j) (point_y K a b j) S.tri.nonzero

def boundaries (k : ℕ) : Submodule K (A.Word → K) :=
  (window K (W.deg A) k).map (S.firstStep A).up ⊔
    (window K ((W.endBoard a b j).deg A) (k+1)).map (S.lastStep A).back

theorem containment (k : ℕ) : S.boundaries A k ≤ window K ((W.middle b j).deg A) (k+1) :=
  sup_le ((S.firstStep A).into_up _) ((S.lastStep A).into_back _)

def excess (k : ℕ) :=
  (window K ((W.middle b j).deg A) (k+1)).map (S.boundaries A k).mkQ

theorem dimension [CharZero K] (k : ℕ) : finrank K (S.excess A k) =
    (S.lastStep A).forward (k+1) - (S.firstStep A).forward k := by
  let R := S.boundaries A k
  let U := (window K (W.deg A) k).map (S.firstStep A).up
  let D := (window K ((W.endBoard a b j).deg A) (k+1)).map (S.lastStep A).back
  have hd : Disjoint U D := by
    refine (S.transverse A).1.mono ?_ ?_
    · rw [← Submodule.map_top]; exact Submodule.map_mono le_top
    · rw [← Submodule.map_top]; exact Submodule.map_mono le_top
  have h := Submodule.finrank_sup_add_finrank_inf_eq U D
  rw [disjoint_iff.mp hd,finrank_bot,add_zero] at h
  have e := rank_restriction R.mkQ (window K ((W.middle b j).deg A) (k+1))
  rw [Submodule.ker_mkQ,inf_eq_right.mpr (S.containment A k),
    window_rank, ← (S.lastStep A).before (k+1)] at e
  change finrank K (S.excess A k) + finrank K (U ⊔ D : Submodule K (A.Word → K)) =
    (S.lastStep A).forward (k+1) + finrank K D at e
  rw [h, ← add_assoc] at e
  rw [← Nat.add_right_cancel e]
  exact (Nat.add_sub_cancel _ (finrank K U)).symm

def bound (U : Board V) := ∑ p : V × V, U p.1 p.2

def size (W : Board V) (a b j : V) :=
  bound W + bound (W.middle b j) + bound (W.endBoard a b j) + 1

omit [Fintype L] in
theorem deg_le (U : Board V) (w : A.Word) : U.deg A w ≤ bound U := by
  apply sum_le_sum
  intro i _
  split <;> simp

theorem word_identity [CharZero K] :
    (1+Polynomial.X)*weights ((W.middle b j).deg A) - Polynomial.X*weights (W.deg A) -
       weights ((W.endBoard a b j).deg A) =
    (Polynomial.X-1)^2 * trunc (fun k => finrank K (S.excess A k)) (size W a b j) := by
  simp_rw [S.dimension A]
  apply (S.firstStep A).identity (S.lastStep A) (S.transverse A).1 (S.transverse A).2
  all_goals
    intro i
    apply lt_of_le_of_lt (deg_le A _ _)
    unfold size
    omega

end Board.Trial

end ModularDefect

end
end CommutingLifts
