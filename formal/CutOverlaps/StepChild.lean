import CutOverlaps.StepMean

/-! Deterministic positive continuation words give two atoms of
the longer prefix partition. -/

noncomputable section
open Set MobiusOverlaps.Cuts
open MeasureTheory hiding cylinder
namespace CutOverlaps.Step
open GroupGain.Prefix

variable {A Y : Type*} {j l b : ℕ}

theorem followed (P : Word A j) (u : Word A l) :
    cylinder 0 P ∩ cylinder j u = cylinder 0 (Fin.append P u) := by
  ext z
  change block 0 j z = P ∧ block j l z = u ↔ block 0 (j+l) z = Fin.append P u
  refine ⟨fun ⟨h,k⟩ => ?_,fun both => ⟨?_,?_⟩⟩
  · funext i
    refine Fin.addCases (motive := fun i => block 0 (j+l) z i = Fin.append P u i)
      (fun a => ?_) (fun a => ?_) i
    · simp only [Fin.append_left]
      exact congrFun h a
    · simp only [Fin.append_right]
      simpa [block] using congrFun k a
  · funext i
    exact (congrFun both (Fin.castAdd l i)).trans (Fin.append_left _ _ i)
  · funext i
    simpa [block] using (congrFun both (Fin.natAdd j i)).trans (Fin.append_right _ _ i)

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    [MeasurableSpace Y]

theorem continuation_part [Nonempty Y] (P : Word A j) (u : Word A l) :
    univ ×ˢ (cylinder 0 P ∩ cylinder j u) ∈ (R A Y (j+l)).parts := by
  rw [followed]
  simpa only [read_extend] using
    R_part (Y := Y) (j := j+l) (MobiusOverlaps.Cuts.extend (Fin.append P u))

variable [MeasurableSingletonClass Y] [Finite Y] (p : Process A)
    (μ : Measure Y) [IsProbabilityMeasure μ] (x : Y → ℤ) (s : Word A b → ℤ)

theorem child_profit (hp : p.Positive) {κ γ : ℝ}
    (hκ : 0 < κ) (hγ : 0 < γ) (cap : γ ≤ 1)
    (P : Word A j) (good : p.good l κ P) (u v : Word A l)
    (f : ℤ → ℝ) (range : ∀ z, f z ∈ Icc 0 1)
    (clear : ∀ y ∈ cylinder 0 P ∩ cylinder j u, ∀ w ∈ cylinder 0 P ∩ cylinder j v,
      γ ≤ response μ x f (s (block 0 b w)) - response μ x f (s (block 0 b y))) :
    reward κ γ * p.law.real (cylinder 0 P) ≤
      profit (μ.prod p.law) (O x s) (R A Y (j+l)) (univ ×ˢ cylinder 0 P) := by
  haveI : Nonempty Y := nonempty_of_isProbabilityMeasure μ
  have m := cylinder_measurable 0 P
  have sub (r : Word A l) : (univ : Set Y) ×ˢ (cylinder 0 P ∩ cylinder j r) ⊆
      univ ×ˢ cylinder 0 P := fun _ h => ⟨h.1,h.2.1⟩
  have vol (D : Set (Path A)) : (μ.prod p.law).real (univ ×ˢ D) = p.law.real D := by
    rw [measureReal_prod_prod,probReal_univ,one_mul]
  have mass (r : Word A l) : κ * (μ.prod p.law).real (univ ×ˢ cylinder 0 P) ≤
      (μ.prod p.law).real (univ ×ˢ (cylinder 0 P ∩ cylinder j r)) := by
    rw [vol,vol]
    exact good r
  have pos (r : Word A l) := (mul_pos hκ (p.cylinder_pos hp P)).trans_le (good r)
  have gap := sample_gap p μ x s f (m.inter (cylinder_measurable j u))
    (m.inter (cylinder_measurable j v)) (pos u) (pos v) clear
  rw [← vol (cylinder 0 P)]
  exact profit_pair _ (MeasurableSet.univ.prod m)
    (continuation_part P u) (continuation_part P v) (sub u) (sub v)
    hκ hγ cap (mass u) (mass v) (sample_known x s f) (fun _ => range _) gap

end CutOverlaps.Step
