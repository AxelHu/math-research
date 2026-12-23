import CutOverlaps.PlaceSelectComplexBox
import CutOverlaps.PlaceSelectConnector

noncomputable section
open Set Filter Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect

open scoped ComplexConjugate
namespace Twist

def Rich (E : Set Mat) : Prop :=
  ∀ X : Mat, X.det ≠ 0 → ∀ f g : Form, f ≠ 0 → g ≠ 0 →
    ∃ h ∈ E, ((X*h).trace^2).im ≠ 0 ∧ f h ≠ 0 ∧ g h ≠ 0

variable {E F : Set Mat} {L R X Y W A B : Mat}

theorem Rich.moved (e : Rich E) (l : L.det ≠ 0) (r : R.det ≠ 0)
    (mem : ∀ h ∈ E, L*h*R ∈ F) : Rich F := by
  intro Z z f g hf hg
  obtain ⟨h,m,b,u,v⟩ := e (R*Z*L) (nonsing (nonsing r z) l) _ _
    (sandwich_ne l r hf) (sandwich_ne l r hg)
  refine ⟨_,mem h m,?_,u,v⟩
  have eq : (Z*(L*h*R)).trace = (R*Z*L*h).trace := by
    rw [← mul_assoc,trace_mul_comm]
    simp only [mul_assoc]
  rw [eq]
  exact b

theorem Rich.connector (e : Rich E) (ok : ∀ Z ∈ E, Signed Z)
    (sx : X.det ≠ 0) (sy : Y.det ≠ 0) (ne : X*W*(Y*W) ≠ Y*W*(X*W)) :
    ∃ h ∈ E, ((X*h).trace^2).im ≠ 0 ∧ Independent (X*h) (Y*h) := by
  have ns := scalar_obstruction sy ne
  obtain ⟨a,b,z,k⟩ := roots (X*Y⁻¹)
  obtain ⟨f,nf,tr⟩ := tested_line ns sx a
  obtain ⟨g,ng,ts⟩ := tested_line ns sx b
  obtain ⟨h,hh,s,u,v⟩ := e X sx f g nf ng
  refine ⟨h,hh,s,?_⟩
  intro y ny t w x r
  have eq := lift_eig sy (ok h hh).ne ny x r
  rcases root_cases z k ny eq with a|a
  · rw [a] at eq
    exact tr h u y ny eq t x
  rw [a] at eq
  exact ts h v y ny eq t x

theorem packet_rich {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (large : 1 < ‖a/b‖) (nr : (a/b).im ≠ 0)
    (full : ∀ i j, B i j ≠ 0) (u : B.det ≠ 0) :
    Rich {H | ∃ k ≤ 1, ∃ i < 9, ∃ j < 45, packet (diag2 a b) B k i j = H} := by
  intro X x f g nf ng
  obtain ⟨k,hk,i,hi,j,hj,s,m,n⟩ := box ha hb large nr full u x nf ng
  exact ⟨_,⟨k,hk,i,hi,j,hj,rfl⟩,s,m,n⟩

end Twist

end CutOverlaps.PlaceSelect
