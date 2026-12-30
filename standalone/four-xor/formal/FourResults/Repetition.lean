module

public import FourLower
public import FourClasses.Repeat
public import FourClasses.Corrected

@[expose] public section

/-!
# Repetition in the coordinate convention of FourClasses

An array of input pairs and a pair of input arrays describe the same
questions. Relabeling identifies both the average and the four strategy
spaces. We then use the local defect on the repeated module itself for
the arbitrary-distribution lower bound.
-/

noncomputable section

namespace FourResults

open Finset FourGame FourAnalysis FourLower
open scoped BigOperators ComplexConjugate

variable {G : Type*} [AddCommGroup G] {D : Diagonal G}
    {F : Pairing G} {s : G × G → Angle}

theorem local_defect (hs : FourClasses.Represents D F s) :
    LocalDefect (AddMonoidHom.fst G G) (AddMonoidHom.snd G G) D.u D.v s := by
  obtain ⟨B,q,_,hq,a,ha⟩ := hs
  have he : s = fun x => q x + (a 0 x.1 + a 1 x.2 + a 2 (D.u x) + a 3 (D.v x)) := by
    funext x
    have hh := ha x
    rw [Pi.sub_apply] at hh
    exact (eq_add_of_sub_eq hh).trans (add_comm _ _)
  rw [he]
  exact add_local (refinement_defect hq) (a 0) (a 1) (a 2) (a 3)

variable [Fintype G]

def score (D : Diagonal G) (s : G × G → Angle) : ℝ :=
  complexBias (AddMonoidHom.fst G G) (AddMonoidHom.snd G G) D.u D.v (cis ∘ s)

def realScore (D : Diagonal G) (s : G × G → Angle) (μ : G × G → ℝ) : ℝ :=
  signBias (AddMonoidHom.fst G G) (AddMonoidHom.snd G G) D.u D.v (weighted μ (cis ∘ s))

theorem score_lower (hs : FourClasses.Represents D F s) (hz : ∀ x, s x + s x = 0) :
    FourClasses.value (FourClasses.rho D F) ≤ score D s :=
  (hs.lower hz).1

theorem real_lower (hs : FourClasses.Represents D F s) (hz : ∀ x, s x + s x = 0)
    {μ : G × G → ℝ} (hm : ∑ x, μ x = 1) : score D s / 8 ≤ realScore D s μ := by
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 8), mul_comm]
  have hsign : Signs (cis ∘ s) := fun x => binary_phase (s x) (hz x)
  exact (uniform_minimal (local_defect hs) hm).trans
    (complex_le_eight _ _ _ _ _ (weighted_real μ hsign))

variable (I : Type*) [Fintype I] [DecidableEq I]

theorem relabel (D : Diagonal G) (s : G × G → Angle) (a b r t : (I → G) → ℂ) :
    bias (AddMonoidHom.fst _ _) (AddMonoidHom.snd _ _) (FourClasses.copies I D).u
      (FourClasses.copies I D).v (cis ∘ FourClasses.repeated I s) a b r t =
    bias (copies I (AddMonoidHom.fst G G)) (copies I (AddMonoidHom.snd G G))
      (copies I D.u) (copies I D.v) (repeated I (cis ∘ s)) a b r t := by
  rw [repeated_phase]
  unfold bias
  congr 1
  symm
  exact Fintype.expect_equiv (Equiv.arrowProdEquivProdArrow I (fun _ => G) (fun _ => G))
    _ _ (fun _ => rfl)

variable [Nonempty I]

theorem score_repeat (hs : FourClasses.Represents D F s) :
    score (FourClasses.copies I D) (FourClasses.repeated I s) = score D s := by
  unfold score
  rw [← (local_defect hs).repeated_exact I]
  unfold complexBias values
  simp only [relabel I D s]

theorem repeated_real (hs : FourClasses.Represents D F s) (hz : ∀ x, s x + s x = 0)
    {μ : (I → G) × (I → G) → ℝ} (hm : ∑ x, μ x = 1) :
    score D s / 8 ≤ realScore (FourClasses.copies I D) (FourClasses.repeated I s) μ := by
  rw [← score_repeat I hs]
  apply real_lower (FourClasses.repeated_rep I hs) _ hm
  intro x
  simp only [FourClasses.repeated, ← sum_add_distrib,hz,sum_const_zero]

/-- Both algebraic minima, the exact complex bias, an arbitrary-law
sign lower bound, and the compressed perfect strategy for one XOR output. -/
theorem repetition (hs : FourClasses.Represents D F s) (hz : ∀ x, s x + s x = 0) :
    let E := FourClasses.copies I D
    let A := FourClasses.orthogonal I F
    let t := FourClasses.repeated I s
    FourClasses.rho E A = FourClasses.rho D F ∧
    FourClasses.least E A = FourClasses.least D F ∧
    score E t = score D s ∧
    (∀ μ : (I → G) × (I → G) → ℝ, (∑ x, μ x) = 1 → score D s / 8 ≤ realScore E t μ) ∧
    PerfectFor (Bool × Fin (FourClasses.least D F).sqrt) E.questions (fun x => cis (t x)) := by
  obtain ⟨hr,hl⟩ := FourClasses.repeated_ranks I hs.admissible
  exact ⟨hr,hl,score_repeat I hs,fun _ hm => repeated_real I hs hz hm,
    FourClasses.repeated_perfect I hs hz⟩

end FourResults
