module
public import CommutingLifts.CumulantsNatural
public import CommutingLifts.CumulantsYoung

/-!
# Integral formulas for normalized inclusions on all rows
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

omit [Fintype T] [IsDomain K] [UniqueFactorizationMonoid K] in
theorem scalar_identify (p : MvPolynomial T ℤ) :
    scalar K (D.identify ℤ p) = D.identify K (scalar K p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [identify,scalar]
  | add p q hp hq => rw [map_add,map_add,hp,hq,map_add,map_add]
  | mul_X p t hp =>
    rw [map_mul,map_mul,hp,map_mul,map_mul]
    have hc : scalar K (color (D.c t)) = color (D.c t) := by
      cases D.c t <;> simp [color,scalar]
    congr 1
    rw [identify,aeval_X,hc,scalar,MvPolynomial.map_X,identify,aeval_X]

omit [Fintype T] in
theorem scalar_whole (π : Part s) :
    (D.whole A ℤ π).map (scalar K) = D.whole A K π := by
  apply Matrix.ext
  intro i j
  let B := Setoid.comap D.c π
  have hb : (g.basisLift A K B j.val).val =
      fun w => scalar K ((g.basisLift A ℤ B j.val).val w) := by
    funext w
    simp only [basisLift,scalar_self]
  change scalar K (g.project A (g.basisLift A ℤ B j.val).val i) =
    g.project A (g.basisLift A K B j.val).val i
  rw [g.scalar_project A K (g.basisLift A ℤ B j.val).property,hb]

theorem scalar_factor (π σ : Part s) :
    scalar K ((D.R A ℤ).display.P π σ) = (D.R A K).display.P π σ := by
  let U := g.tableData A D.c D.b D.ok
  change scalar K ((U.edges ℤ).diff π σ D.b) = (U.edges K).diff π σ D.b
  rw [PairTable.Data.diff,PairTable.Data.diff,_root_.map_prod]
  apply Finset.prod_congr rfl
  intro e _
  rw [map_pow]
  congr 1
  exact (map_sub (scalar K) (X e.val.1) (X e.val.2)).trans (by simp [U,Counts.edges,scalar])

theorem scalar_step (π σ : Part s) (h : σ ≤ π) :
    ((D.R A ℤ).display.step π σ h).map (scalar K) = (D.R A K).display.step π σ h := by
  have he := congrArg (fun X => X.map (scalar K)) (D.transition (K := ℤ) A π σ h)
  apply D.cancel A σ
  apply Matrix.ext
  intro i j
  apply mul_left_cancel₀ ((D.R A K).display.nonvanish π σ h)
  have hh := congrFun (congrFun he i) j
  rw [D.scalar_whole,D.transition A π σ h,Matrix.smul_apply,smul_eq_mul,Matrix.map_apply,
    Matrix.smul_apply,smul_eq_mul,map_mul,D.scalar_factor] at hh
  rw [← D.scalar_whole A K σ,← Matrix.map_mul,Matrix.map_apply,← hh]
  rw [D.scalar_whole]

theorem scalar_T (π σ : Part s) (h : σ ≤ π) :
    ((D.F A ℤ).T π σ h).map (scalar K) = (D.F A K).T π σ h := by
  change (((D.R A ℤ).display.step π σ h).map (D.identify ℤ)).map (scalar K) =
    ((D.R A K).display.step π σ h).map (D.identify K)
  rw [← D.scalar_step A K]
  exact Matrix.ext fun _ _ => D.scalar_identify _ _

end Grid.Setting

end Cumulants

end
end CommutingLifts
