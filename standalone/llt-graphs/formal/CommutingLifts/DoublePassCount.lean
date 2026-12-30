module
public import CommutingLifts.DoublePassSymmetric

/-!
# The ordered and symmetric dimension formulas on the concrete transition
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace DoublePass

open scoped Classical

open Module LinearMap

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {R : ℕ} (A : Board K V R)

theorem equalSize {W U : Type*} [AddCommGroup W] [AddCommGroup U] [Module K W] [Module K U]
    (f : V →ₗ[K] W) (g : V →ₗ[K] U)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (h : ∀ q, f q = 0 ↔ g q = 0) :
    finrank K W = finrank K U := by
  have hk : ker f = ker g := by ext; exact h _
  rw [← (f.quotKerEquivOfSurjective hf).finrank_eq,
    ← (g.quotKerEquivOfSurjective hg).finrank_eq, hk]

namespace Board

def u (i j : ℕ) := finrank K (V ⧸ A.box i j)
def g (i : ℕ) := finrank K (V ⧸ A.coin i)

theorem u_flip (i j : ℕ) : A.u i j = A.u j i := by
  refine equalSize (A.box i j).mkQ ((A.box j i).mkQ.comp A.s) (A.box i j).mkQ_surjective
    ((A.box j i).mkQ_surjective.comp (fun z => ⟨A.s z,A.ss z⟩)) ?_
  intro q
  rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_eq_zero]
  exact ⟨A.box_flip, fun h => by simpa [A.ss] using A.box_flip h⟩

theorem whole : A.box (R+1) (R+1) = ⊥ := by simp [box,A.xn,A.yn]

theorem g_top : A.g (R+1) = finrank K (V ⧸ A.neg) := by
  rw [g,coin,A.whole,sup_bot_eq]

theorem u_top : A.u (R+1) (R+1) = finrank K V := by
  rw [u,A.whole]
  refine equalSize (⊥ : Submodule K V).mkQ (LinearMap.id : V →ₗ[K] V)
    (Submodule.mkQ_surjective _) Function.surjective_id ?_
  intro x
  simp [Submodule.Quotient.mk_eq_zero]

theorem x_top (a : ℕ) : A.u a (R+1) = finrank K (V ⧸ range (A.x^a)) := by
  rw [u, show A.box a (R+1) = range (A.x^a) by simp [box,A.yn]]

theorem y_top (b : ℕ) : A.u b (R+1) = finrank K (V ⧸ range (A.y^b)) := by
  rw [A.u_flip]
  rw [u, show A.box (R+1) b = range (A.y^b) by simp [box,A.xn]]

variable [FiniteDimensional K V]

theorem ordered {i j : ℕ} (hij : i ≤ j) (hj : j ≤ R) :
    A.step.u (i+1) (j+1) + finrank K A.neg =
    A.u (R+1) (R+1) + A.u i (R+1) + A.u j (R+1) + A.u i j + finrank K (A.minor i j) := by
  let P := A.neg.map ((A.packet i j).comp A.loss)
  have h : A.step.u (i+1) (j+1) = finrank K (A.Table i j ⧸ P) := by
    let Q := A.step.box (i+1) (j+1)
    refine equalSize (Q.mkQ.comp A.plane) (P.mkQ.comp (A.packet i j))
      (Q.mkQ_surjective.comp A.plane_surjective) (P.mkQ_surjective.comp (A.packet_surjective i j)) ?_
    intro q
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact A.packet_criterion (hij.trans hj) hj q
  have hp : finrank K P + finrank K (A.minor i j) = finrank K A.neg := by
    rw [← A.loss_kernel hij]
    exact rank_at A.neg ((A.packet i j).comp A.loss)
  have he := P.finrank_quotient_add_finrank
  have ht : finrank K (A.Table i j) =
      A.u (R+1) (R+1) + A.u i (R+1) + A.u j (R+1) + A.u i j := by
    rw [A.u_top, A.x_top i, A.y_top j]
    simp only [Table, finrank_prod, u, add_assoc]
  omega

theorem symmetric [CharZero K] {i : ℕ} (hi : i ≤ R) :
    A.step.g (i+1) = A.g (R+1) + A.u i (R+1) + A.g i := by
  have h : A.step.g (i+1) = finrank K (A.HalfTable i) := by
    let Q := A.step.coin (i+1)
    refine equalSize (Q.mkQ.comp A.plane) (A.halfPacket i)
      (Q.mkQ_surjective.comp A.plane_surjective) (A.half_surj i) ?_
    intro q
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact A.half_criterion hi q
  rw [h, A.g_top, A.x_top i]
  simp only [HalfTable, finrank_prod, g, add_assoc]

end Board

end DoublePass

end
end CommutingLifts
