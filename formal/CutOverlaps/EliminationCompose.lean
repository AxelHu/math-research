import CutOverlaps.EliminationRename

/-! Composition of two algebraic graphs. The middle function
is required to be injective on the working open set. -/

noncomputable section
open MvPolynomial Set
namespace CutOverlaps.Elimination

variable {U : Set ℂ} {f g : ℂ → ℂ} {d e : ℕ}

def Graph (d : ℕ) (f : ℂ → ℂ) (U : Set ℂ) : Prop :=
  ∃ p : Poly, p ≠ 0 ∧ p ∈ box d d 0 ∧ ∀ x ∈ U, eval ![x,f x,0] p = 0

theorem Graph.more (h : Graph d f U) (big : d ≤ e) : Graph e f U := by
  obtain ⟨p,hp,size,eq⟩ := h
  obtain ⟨x,y,z⟩ := inside.mp size
  exact ⟨p,hp,inside.mpr ⟨x.trans big,y.trans big,z⟩,eq⟩

theorem triple_cont {a b c : ℂ → ℂ}
    (f : ContinuousOn a U) (g : ContinuousOn b U) (h : ContinuousOn c U) :
    ∀ i : Fin 3, ContinuousOn (fun x => ![a x,b x,c x] i) U := by
  intro i
  fin_cases i
  · exact f
  · exact g
  exact h

theorem Graph.compose (outer : Graph d f U) (inner : Graph e g U)
    (pd : 0 < d) (pe : 0 < e) (op : IsOpen U)
    (cf : ContinuousOn f U) (cg : ContinuousOn g U)
    (image : MapsTo g U U) (inj : InjOn g U) :
    Graph (8*e*d) (f ∘ g) U := by
  obtain ⟨p,hp,sp,fp⟩ := inner
  obtain ⟨q,hq,sq,fq⟩ := outer
  let w (z : ℂ) := ![z,(f ∘ g) z,g z]
  have first (z) (hz : z ∈ U) : eval (w z) (switch 1 p) = 0 :=
    (first_switch _ _ _ sp).trans (fp z hz)
  have second (z) (hz : z ∈ U) : eval (w z) (switch 0 q) = 0 :=
    (second_switch _ _ _ sq).trans (fq _ (image hz))
  have left := switch_ne 1 hp
  have right := switch_ne 0 hq
  have shared := common left right (switch_zero 1 sp) (switch_zero 0 sq)
  have cont : ∀ i, ContinuousOn (fun z => w z i) U :=
    triple_cont continuousOn_id (cf.comp cg image) cg
  obtain ⟨u,ne,small,finish⟩ := project left right shared pe pd
    (switch_small 1 sp) (switch_small 0 sq) op cont inj first second
  exact ⟨u,ne,small,fun z hz => (last (z := g z) small).symm.trans (finish z hz)⟩

end CutOverlaps.Elimination
