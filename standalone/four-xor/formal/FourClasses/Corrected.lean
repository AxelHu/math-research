module

public import FourClasses.Exact
public import FourLower.Local

@[expose] public section

/-! # Transferring the lower bound to a sign in the same class -/

noncomputable section
namespace FourClasses

open FourGame FourAnalysis FourLower

variable {G : Type*} [AddCommGroup G] {D : Diagonal G} {A : Pairing G}
variable {s q : G × G → Angle}

theorem Local.equivalence (h : Local D (s-q)) :
    LocalEq (AddMonoidHom.fst G G) (AddMonoidHom.snd G G) D.u D.v
      (phase ∘ q) (phase ∘ s) := by
  obtain ⟨f,hf⟩ := h
  refine ⟨phase ∘ f 0,phase ∘ f 1,phase ∘ f 2,phase ∘ f 3,fun _ => phase_norm _,
    fun _ => phase_norm _,fun _ => phase_norm _,fun _ => phase_norm _,fun x => ?_⟩
  have he := hf x
  rw [Pi.sub_apply] at he
  simp only [Function.comp_apply, ← phase_add, AddMonoidHom.fst_apply,
    AddMonoidHom.snd_apply]
  apply congrArg phase
  rw [eq_add_of_sub_eq he]
  abel

theorem Represents.lower [Fintype G] (hs : Represents D A s) (hz : ∀ x, s x + s x = 0) :
    value (rho D A) ≤ complexBias (AddMonoidHom.fst G G) (AddMonoidHom.snd G G)
      D.u D.v (phase ∘ s) ∧
    value (rho D A) / 8 ≤ signBias (AddMonoidHom.fst G G) (AddMonoidHom.snd G G)
      D.u D.v (phase ∘ s) := by
  obtain ⟨B,q,hb,hq,hl⟩ := hs
  obtain ⟨p,t,r,u,hp,ht,hr,hu,h⟩ := exact_attained hb hq
  have hi := (h.symm.le.trans
    (le_complex _ _ _ _ _ hp.bounded ht.bounded hr.bounded hu.bounded)).trans_eq
      hl.equivalence.invariant
  have hs' : Signs (phase ∘ s) := fun x => binary_phase _ (hz x)
  refine ⟨hi,(div_le_iff₀ (by norm_num : (0 : ℝ) < 8)).mpr ?_⟩
  rw [mul_comm]
  exact hi.trans (complex_le_eight _ _ _ _ _ hs'.real)

end FourClasses
end
