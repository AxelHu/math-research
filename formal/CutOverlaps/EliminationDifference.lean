import CutOverlaps.EliminationLinear

/-! Differences of two algebraic function branches have
equations with controlled degrees in both variables. -/

noncomputable section
open MvPolynomial Set
namespace CutOverlaps.Elimination

variable {U : Set ℂ} {f g : ℂ → ℂ} {d e : ℕ}

theorem Graph.difference (left : Graph d f U) (right : Graph e g U)
    (pd : 0 < d) (pe : 0 < e) (op : IsOpen U)
    (cf : ContinuousOn f U) (cg : ContinuousOn g U) :
    Graph (8*d*(2*e)) (fun z => f z - g z) U := by
  obtain ⟨p,hp,sp,fp⟩ := left
  obtain ⟨q,hq,sq,fq⟩ := right
  let w (z : ℂ) := ![z,f z - g z,f z]
  have first (z) (hz : z ∈ U) : eval (w z) (switch 1 p) = 0 :=
    (first_switch _ _ _ sp).trans (fp z hz)
  have second (z) (hz : z ∈ U) : eval (w z) (shear q) = 0 := by
    dsimp only [w]
    rw [shear_eval _ _ _ sq,sub_sub_cancel]
    exact fq z hz
  have left_ne := switch_ne 1 hp
  have shared := shear_shared left_ne hq (switch_zero 1 sp) (inside.mp sq).2.2
  have cont : ∀ i, ContinuousOn (fun z => w z i) U :=
    triple_cont continuousOn_id (cf.sub cg) cf
  obtain ⟨u,ne,small,finish⟩ := project left_ne (shear_ne hq) shared pd
    (show 0 < 2*e by positivity) (switch_small 1 sp) (shear_small sq) op cont
    (show InjOn (fun z => w z 0) U from injOn_id U) first second
  exact ⟨u,ne,small,fun z hz => (last (z := f z) small).symm.trans (finish z hz)⟩

end CutOverlaps.Elimination
