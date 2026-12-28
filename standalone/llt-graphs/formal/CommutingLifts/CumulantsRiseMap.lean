module
public import CommutingLifts.CumulantsRise
public import CommutingLifts.CumulantsOnTop

/-!
# Graded shift maps with the normalized matrix identity
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Grid.Setting
open ColorTable Equiv Matrix Restrictions Coordinate Stock MvPolynomial Cochains
open scoped Classical

variable {V C T L K : Type*} [LinearOrder V] [LinearOrder C] [LinearOrder T]
    [Fintype V] [Fintype C] [Fintype T] [LinearOrder L] [Fintype L]
    {g : Grid V C T} {s : ℕ} {D B : g.Setting s} {e : Pairs T}
    (A : Stock V L) [CommRing K] [IsDomain K] [UniqueFactorizationMonoid K]

namespace Rise
open Degree
variable (h : Rise D B e) (K : Type*) [CommRing K] [IsDomain K] [UniqueFactorizationMonoid K]
include h

omit [Fintype T] in
theorem index (π : Part s) : Setoid.comap D.c π = Setoid.comap B.c π := by rw [h.col]

theorem change_T (π σ : Part s) (k : σ ≤ π) :
    D.multiplier e σ K • (D.F A K).T π σ k = D.multiplier e π K • (B.F A K).T π σ k := by
  have ht := compare_step (D := D) (B := B) A (h.index π) (h.index σ) k k
    (h.ratio (K := K) π σ k)
  apply Matrix.ext
  intro a b
  have he := congrArg (D.identify K) (congrFun (congrFun ht a) b)
  rw [Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul,map_mul,map_mul,
    D.factor_spec,D.factor_spec] at he
  have id : D.identify K = B.identify K := by rw [identify,identify,h.col]
  change D.multiplier e σ K * D.identify K ((D.R A K).display.step π σ k a b) =
    D.multiplier e π K * B.identify K ((B.R A K).display.step π σ k a b)
  rw [← id]
  exact he

theorem change_act {M : Type*} [LinearOrder M] [Fintype M] {U : Stock V M}
    {P : Matrix U.Word A.Word K} (hP : A.Natural U P) (π : Part s) :
    D.choose hP π = B.choose hP π := by
  rw [choose,choose,same_choice (D := D) (B := B) A (h.index π) hP,identify,identify,h.col]

def inclusion :
    System.Transport (D.F A K) (B.F A K) (Subposet.same s) where
  atPart π := D.multiplier e π K • LinearMap.id
  respect π x := by
    change (B.F A K).T π ⊥ bot_le *ᵥ (D.multiplier e π K • x) =
      D.multiplier e ⊥ K • ((D.F A K).T π ⊥ bot_le *ᵥ x)
    rw [mulVec_smul,← smul_mulVec,← smul_mulVec,change_T A h]

theorem preserves (d : ℕ) :
    (h.inclusion A K).Preserves (D.w A) d (B.w A) d := by
  intro π x a
  change slice (B.w A π a) d (D.multiplier e π K * x a) =
    D.multiplier e π K * slice (D.w A π a) d (x a)
  rw [h.weights A π a]
  have hc (u : Clr s) : (color u : Pol K s).IsHomogeneous 1 := by
    cases u with
    | none => exact isHomogeneous_zero _ _ _
    | some x => exact isHomogeneous_X _ _
  by_cases he : D.joined e π
  · rw [multiplier,ite_eq_left he,ite_eq_left he]
    exact Degree.times ((hc _).sub (hc _)) _ _ _
  · rw [multiplier,ite_eq_right he,ite_eq_right he,add_zero,one_mul,one_mul]

def morph (d : ℕ) :=
  (h.inclusion A K).morph (g.grade _ _ _ D.ok) (g.grade _ _ _ B.ok) (h.preserves A K d)

def shift (d : ℕ) : D.H A K d →ₗ[K] B.H A K d := (h.morph A K d).top s

theorem on_class (d : ℕ) (x : System.Term (D.w A) d K (s+1)) :
    h.shift A K d (D.quotient d A K x) = B.quotient d A K ((h.morph A K d).app _ x) := rfl

end Rise
end Grid.Setting

end Cumulants

end
end CommutingLifts
