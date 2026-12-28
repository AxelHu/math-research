module
public import CommutingLifts.CumulantsPlan

/-!
# The contracted cube is equivariantly the cube of kernels
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Grid
open ColorTable Restrictions Setting Cube Cube.Vertex
open scoped Classical

variable {V C T L K : Type*} [LinearOrder V] [LinearOrder C] [LinearOrder T]
    [Fintype V] [Fintype C] [Fintype T] [LinearOrder L] [Fintype L]
    {g : Grid V C T} {s n : ℕ}

namespace Plan
open Equiv Stock

variable (P : g.Plan s n) (K : Type*) [CommRing K] [IsDomain K] [UniqueFactorizationMonoid K]
    (d : ℕ)

def cube : Box K n where
  V x := (P.atV x).RSpace d K
  edge h := (P.rise h).shift (standard V) K d

theorem squares : (P.cube K d).Commutes := by
  intro i j a b c u h₁ h₂ h₃ h₄ v
  exact (Rise.commute (standard V) (P.rise h₁) (P.rise h₄)
    (P.rise h₂) (P.rise h₃) K d v).symm

def action (σ : Perm V) : (P.cube K d).Family (P.cube K d) :=
  fun x => (P.atV x).rep d K σ

theorem equivariance (σ : Perm V) : Box.Compatible (P.action K d σ) := by
  intro i x y h v
  exact act_shift _ _ (act_nat K σ) (P.rise h) d v

def Loops : Prop := ∀ i, P.c (P.pair i).val.1 = P.c (P.pair i).val.2

theorem no_edges (h : P.Loops) : (P.cube K d).Vanishes := by
  intro i x y u v
  exact (P.rise u).loop_vanish _ K (h i) d v

variable (Q : g.Plan (s+1) (n+1)) (H : Fusion (Q.c Q.first.val.1) (Q.c Q.first.val.2))

/-- The kernel cube after contracting the first direction. -/
def kernels : ((Q.shrink H).cube K d).Kernels (Q.cube K d) where
  square := Q.squares K d
  j x := (Q.rise (.head x)).link (standard V) K H d
  chain := by
    intro i x y e v
    exact ((Q.rise (.head x)).natural_link (standard V) K H (Q.rise (.head y)) H rfl
      (Q.rise (.later false e)) (Q.rise (.later true e)) ((Q.shrink H).rise e) d v).symm
  inject i := ((Q.rise (.head i)).shift_exact (standard V) K H d).1
  mid i := ((Q.rise (.head i)).shift_exact (standard V) K H d).2.1
  onto i := ((Q.rise (.head i)).shift_exact (standard V) K H d).2.2

theorem kernel_act (σ : Perm V) (i : Vertex n) (v : ((Q.shrink H).cube K d).V i) :
    Q.action K d σ (bit false i) ((Q.kernels K d H).j i v) =
      (Q.kernels K d H).j i ((Q.shrink H).action K d σ i v) :=
  ((Q.rise (.head i)).act_link (standard V) K H _ (act_nat K σ) d v).symm

end Plan
end Grid

end Cumulants

end
end CommutingLifts
