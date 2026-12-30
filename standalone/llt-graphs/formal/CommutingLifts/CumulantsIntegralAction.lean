module
public import CommutingLifts.CumulantsScalarChain
public import CommutingLifts.CumulantsBaseChange

/-!
# The integral action on the actual tableau cochains
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants
namespace Grid.Setting
open ColorTable Equiv Matrix Restrictions Coordinate MvPolynomial Stock
open scoped Classical

variable {V C T L : Type*} [LinearOrder V] [LinearOrder C] [LinearOrder T]
    [Fintype V] [Fintype C] [Fintype T] [LinearOrder L] [Fintype L]
    {g : Grid V C T} {s : ℕ} (D : g.Setting s)
    (A : Stock V L) (K : Type*) [CommRing K] [IsDomain K] [UniqueFactorizationMonoid K]

theorem scalar_action (π : Part s) (σ : Perm V) :
    (D.choose (act_nat ℤ σ) π).map (scalar K) = D.choose (act_nat K σ) π := by
  have hp : ((action ℤ σ).map (MvPolynomial.C (σ := T))).map (scalar K) =
      (action K σ).map MvPolynomial.C := by
    apply Matrix.ext
    intro i j
    simp only [action,of_apply,Matrix.map_apply]
    split <;> simp
  have hm : (D.matrix (act_nat ℤ σ) π).map (scalar K) = D.matrix (act_nat K σ) π := by
    apply D.cancel _ π
    rw [D.formula,← D.scalar_whole (standard V) K,← Matrix.map_mul,D.formula,Matrix.map_mul,hp]
  rw [choose,choose,← hm]
  exact Matrix.ext fun _ _ => D.scalar_identify _ _

theorem scalar_cochain (σ : Perm V) (n : ℕ) (v : (D.F (standard V) ℤ).diagram.Vec n) :
    (D.F (standard V) ℤ).extendCoeffs (D.F (standard V) K)
        (D.cochain (act_nat ℤ σ) n v) =
      D.cochain (act_nat K σ) n
        ((D.F (standard V) ℤ).extendCoeffs (D.F (standard V) K) v) := by
  funext e
  let x : g.Tableau (standard V) → Pol ℤ s := fun i => v ⟨e.1,i⟩
  have he := System.scalar_vec (K := K) (D.choose (act_nat ℤ σ) (e.1.val.headD ⊤)) x
  rw [D.scalar_action] at he
  exact congrFun he e.2

variable (d : ℕ)
theorem scalar_graded (σ : Perm V) (n : ℕ) (x : System.Term (D.w (standard V)) d ℤ n) :
    System.change (D.w (standard V)) d K (D.gradedMap d (act_nat ℤ σ) n x) =
      D.gradedMap d (act_nat K σ) n (System.change (D.w (standard V)) d K x) := by
  let F := D.F (standard V) ℤ
  let G := D.F (standard V) K
  apply G.push_inj (D.w (standard V)) d _
  rw [← F.extend_push G,D.realizes,D.scalar_cochain,F.extend_push G,← D.realizes]

end Grid.Setting

end Cumulants

end
end CommutingLifts
