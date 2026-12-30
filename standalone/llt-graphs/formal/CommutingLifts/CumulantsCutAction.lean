module
public import CommutingLifts.CumulantsCutComponents

/-!
# The transpose action on the presentation of the actual cumulant module
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Restrictions.System
open Chains Coordinate Matrix Cochains Coordinate.PowerBox
open scoped Classical

variable {s k n N : ℕ} {I K : Type*} [LinearOrder I] [Fintype I]
    [CommRing K] [IsDomain K] (F : System K s I)
attribute [local instance] ChainWeight.partType ChainWeight.cellType

attribute [local instance] slots projective

theorem cuts_natural (f : Morph F.diagram.complex F.diagram.complex)
    (u : (I → Pol K s) →ₗ[Pol K s] (I → Pol K s))
    (hr : ∀ v, u (F.readAt (root s) v) = F.readAt (root s) (f.app 1 v))
    (a : Forms K s I) (v : F.Total) :
    F.pairCuts (a.comp u) v = F.pairCuts a (f.top s v) := by
  have he : (a.comp u).comp (F.readAt (root s)) = (a.comp (F.readAt (root s))).comp (f.app 1) :=
    LinearMap.ext fun v => congrArg a (hr v)
  change F.beforeCuts ((a.comp u).comp (F.readAt (root s))) v = _
  rw [he]
  exact F.polynomial_resolution.dual_natural F.polynomial_resolution f
    (a.comp (F.readAt (root s))) v

end Restrictions.System


namespace Grid.Setting
open ColorTable Equiv Matrix Restrictions Coordinate Stock MvPolynomial Cochains
open scoped Classical

variable {V C T L K : Type*} [LinearOrder V] [LinearOrder C] [LinearOrder T]
    [Fintype V] [Fintype C] [Fintype T] [LinearOrder L] [Fintype L]
    {g : Grid V C T} {s : ℕ} (D : g.Setting s)
    (A : Stock V L) [CommRing K] [IsDomain K] [UniqueFactorizationMonoid K]

open System
attribute [local instance] ChainWeight.partType ChainWeight.cellType System.slots System.projective

variable {M : Type*} [LinearOrder M] [Fintype M] (B : Stock V M)
    {P : Matrix B.Word A.Word K} (hP : A.Natural B P) (d : ℕ)

def onResolution (hP : A.Natural B P) : Morph (D.F A K).diagram.complex (D.F B K).diagram.complex where
  app n :=
    { toFun := D.cochain hP n
      map_add' := map_add _
      map_smul' := fun r v => by
        funext e
        exact congrFun (map_smul (D.choose hP (e.1.val.headD ⊤)).mulVecLin r
          (fun i => v ⟨e.1,i⟩)) e.2 }
  sq _ v := System.chain_map _ _ (D.compatible hP) v

theorem resolution_top (x : D.H A K d) :
    (D.onResolution A B hP).top s
      ((D.F A K).intoTotal (D.w A) d (g.grade A D.c D.b D.ok) x) =
      (D.F B K).intoTotal (D.w B) d (g.grade B D.c D.b D.ok) (D.onTop d hP x) := by
  obtain ⟨u,rfl⟩ := D.surj d A K x
  rw [D.on_class]
  apply congrArg ((D.F B K).diagram.complex.cls s)
  exact (D.realizes d hP _ u).symm

variable (K : Type*) [CommRing K] [IsDomain K] [UniqueFactorizationMonoid K]

theorem pairCuts_action (σ : Perm V) (a : Forms K s (g.Tableau (standard V)))
    (v : (D.F (standard V) K).Total) :
    (D.F (standard V) K).pairCuts
      (a.comp (D.choose (act_nat K σ) ⊤).mulVecLin) v =
    (D.F (standard V) K).pairCuts a
      ((D.onResolution (standard V) (standard V) (act_nat K σ)).top s v) :=
  (D.F (standard V) K).cuts_natural
    (D.onResolution (standard V) (standard V) (act_nat K σ))
    (D.choose (act_nat K σ) ⊤).mulVecLin (fun _ => rfl) a v

/-- Inverse on the group element on the dual side: the presentation carries
the contragredient of precisely the action used in the cumulant theorem. -/
theorem cut_equivariant (σ : Perm V) (a : Forms K s (g.Tableau (standard V)))
    (v : D.RSpace d K) :
    (D.F (standard V) K).pairCuts
      (a.comp (D.choose (act_nat K σ⁻¹) ⊤).mulVecLin)
      ((D.F (standard V) K).intoTotal (D.w (standard V)) d (g.grade _ _ _ D.ok) v) =
    (D.F (standard V) K).pairCuts a
      ((D.F (standard V) K).intoTotal (D.w (standard V)) d (g.grade _ _ _ D.ok)
        (D.rep d K σ⁻¹ v)) := by
  rw [D.pairCuts_action,D.resolution_top]
  rfl

end Grid.Setting

end Cumulants

end
end CommutingLifts
