module
public import PriceParity.Frame

@[expose] public section

/-!
# Frames for arbitrary finite families and their powers
-/

namespace PhasePrices.Parity

noncomputable section
open Finset Module Submodule

universe u

variable {K : Type u} {I J : Type*} [Field K] [Fintype I] [Fintype J] [Nonempty J]
    {U X Y Z : Type u} [AddCommGroup U] [Module K U]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [AddCommGroup Z] [Module K Z] {L : J → I → K}

theorem assemble {q : Code K I} (hq : Quadratic L q.phase)
    (A : Type) [iA : Fintype A] (f : A → Code K I) :
    ∃ z, code L z = code L q + ∑ i, code L (f i) ∧ Nonempty (Frame L z f) := by
  revert f
  refine Fintype.induction_empty_option (P := fun B [Fintype B] =>
    ∀ g : B → Code K I, ∃ z, code L z = code L q + ∑ i, code L (g i) ∧
      Nonempty (Frame L z g)) ?_ ?_ ?_ A
  · intro A B _ e ih f
    let _ := Fintype.ofEquiv B e.symm
    obtain ⟨z,hz,⟨p⟩⟩ := ih (f ∘ e)
    refine ⟨z,?_,?_⟩
    · rw [← Equiv.sum_comp e (fun b => code L (f b))]
      exact hz
    have hh : ((f ∘ e) ∘ e.symm) = f := by funext i; simp
    exact hh ▸ (show Nonempty (Frame L z ((f ∘ e) ∘ e.symm)) from ⟨p.reindex e.symm⟩)
  · intro f
    exact ⟨q,by simp,⟨.empty L hq f⟩⟩
  · intro A _ ih f
    obtain ⟨z,hz,⟨p⟩⟩ := ih (fun i => f (some i))
    refine ⟨z.sum (f none),?_,⟨p.cons f⟩⟩
    rw [← code_sum,hz,Fintype.sum_option]
    ac_rfl

lemma quadratic_copies {q : Code K I} (hq : Quadratic L q.phase) (m : ℕ) :
    ∃ z, code L z = m • code L q ∧ Quadratic L z.phase := by
  induction m with
  | zero => exact ⟨blank K I,(zero_smul _ _).symm,quadratic_trivial L⟩
  | succ m ih =>
    obtain ⟨z,hz,hh⟩ := ih
    exact ⟨z.sum q,by rw [← code_sum,succ_nsmul,hz],hh.join hq⟩

theorem Presentation.frame {x : States L} (p : Presentation x) (m : ℕ) :
    ∃ z, code L z = m • x ∧
      Nonempty (Frame L z (fun i : Fin m × p.indices => p.part i.2)) := by
  obtain ⟨q,hq,hh⟩ := quadratic_copies p.hq m
  obtain ⟨z,hz,r⟩ := assemble hh (Fin m × p.indices) (fun i => p.part i.2)
  refine ⟨z,hz.trans ?_,r⟩
  rw [hq,Fintype.sum_prod_type]
  change m • code L p.quad + ∑ _ : Fin m, ∑ i, code L (p.part i) = _
  rw [sum_const,card_univ,Fintype.card_fin,← smul_add,p.total.symm]


end
end PhasePrices.Parity
