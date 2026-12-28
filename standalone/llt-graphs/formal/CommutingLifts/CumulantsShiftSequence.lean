module
public import CommutingLifts.CumulantsRiseKernel
public import CommutingLifts.CumulantsFrobenius

/-!
# The shift exact sequence, including the fiber at the merged colors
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

variable (D) (K : Type*) [CommRing K] [IsDomain K] [UniqueFactorizationMonoid K] (d : ℕ)

abbrev complex := (D.F A K).finiteComplex (D.w A) d (g.grade _ _ _ D.ok)

theorem below : (D.complex A K d).Below s :=
  (D.F A K).below (D.w A) d (g.grade _ _ _ D.ok)

omit [Fintype L] [IsDomain K] [UniqueFactorizationMonoid K] in
theorem terminal (y : System.Term (D.w A) d K (s+2)) : y = 0 := by
  funext x
  have hh := chains_end x.1.property
  omega

theorem full : (D.complex A K d).d (s+1) = 0 :=
  LinearMap.ext fun _ => D.terminal A K d _

def operator {M : Type*} [LinearOrder M] [Fintype M] {U : Stock V M}
    {P : Matrix U.Word A.Word K} (hP : A.Natural U P) :
    Morph (D.complex A K d) (D.complex U K d) where
  app := D.gradedMap d hP
  sq := D.chain d hP

theorem operator_top {M : Type*} [LinearOrder M] [Fintype M] {U : Stock V M}
    {P : Matrix U.Word A.Word K} (hP : A.Natural U P) :
    (D.operator A K d hP).top s = D.onTop d hP := rfl

end Grid.Setting


namespace Grid.Setting
open ColorTable Equiv Matrix Restrictions Coordinate Stock MvPolynomial Cochains
open scoped Classical

variable {V C T L K : Type*} [LinearOrder V] [LinearOrder C] [LinearOrder T]
    [Fintype V] [Fintype C] [Fintype T] [LinearOrder L] [Fintype L]
    {g : Grid V C T} {s : ℕ} {D B : g.Setting (s+1)} {e : Pairs T}
    (A : Stock V L) [CommRing K] [IsDomain K] [UniqueFactorizationMonoid K]

namespace Rise
variable (h : Rise D B e) (K : Type*) [CommRing K] [IsDomain K] [UniqueFactorizationMonoid K]
    (H : Fusion (D.c e.val.1) (D.c e.val.2))

variable (d : ℕ)

/-- Short exact sequence on the finite slices, in every polynomial degree. -/
def seq :
    Sequence (D.complex A K d) (B.complex A K d) ((B.fuse H).complex A K d) where
  j := h.morph A K d
  p := (B.restriction A H K).morph (g.grade _ _ _ B.ok) (g.grade _ _ _ (B.fuse H).ok)
    (B.restriction_grade A H K d)
  inj _ := (h.inclusion A K).grade_inj (h.preserves A K d) (h.one_to_one A K H.ne)
  mid n := (h.inclusion A K).grade_exact (B.restriction A H K)
    (h.preserves A K d) (B.restriction_grade A H K d) (h.middle A K H n)
  onto n := (B.restriction A H K).grade_surj (B.restriction_grade A H K d)
    (B.restriction_surj A H K n)

def link : (B.fuse H).H A K d →ₗ[K] D.H A K d :=
  (h.seq A K H d).connect s ((B.fuse H).full A K d)

theorem shift_exact :
    Function.Injective (h.link A K H d) ∧
    Function.Exact (h.link A K H d) (h.shift A K d) ∧
    Function.Surjective (h.shift A K d) :=
  ⟨(h.seq A K H d).inject s _ (B.below A K d),
   (h.seq A K H d).exact s _,
   (h.seq A K H d).onto_top s ((B.fuse H).terminal A K d)⟩

end Rise
end Grid.Setting

end Cumulants

end
end CommutingLifts
