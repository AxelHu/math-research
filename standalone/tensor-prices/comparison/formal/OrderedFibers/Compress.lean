module

public import OrderedFibers.Fiber

@[expose] public section

/-!
# Joint correlation after compression

The equality is for each test, including tests that process the
whole input string. Only the compressed amplitudes factor.
-/

noncomputable section
namespace OrderedPhases.Power.Fibers

variable {X J D I : Type} [Fintype X] [Fintype J] [DecidableEq J] [Fintype D]
  [DecidableEq D] [Fintype I] [DecidableEq I]
  (L : J → X → D) (μ : I → Law X) (q : I → X → Circle)

def response (f : J → (I → D) → Ball) (d : I → J → D) : ℂ :=
  ∏ j, (f j (fun i => d i j)).val

theorem compress (f : J → (I → D) → Ball) :
    payoff (jointReadouts L) (jointLaw μ) (jointPhase q) f =
      ∑ d : I → J → D, (∏ i, amplitude L (μ i) (q i) (d i)) * response f d := by
  have hp (d : I → J → D) :
      ∏ i, amplitude L (μ i) (q i) (d i) =
      ∑ x : I → X, ∏ i, part L (μ i) (q i) (x i) (d i) :=
    Fintype.prod_sum (fun i x => part L (μ i) (q i) x (d i))
  simp only [payoff, hp, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_eq_single (fun i => key L (x i))]
  · have he : (jointPhase q x : ℂ) = ∏ i, (q i (x i) : ℂ) :=
      map_prod Circle.coeHom _ _
    rw [he]
    simp only [part, ite_true, Finset.prod_mul_distrib, jointLaw, Complex.ofReal_prod]
    rfl
  · intro d _ hd
    have hn : ¬ ∀ i, key L (x i) = d i := fun h => hd (funext h).symm
    obtain ⟨i, hi⟩ := not_forall.mp hn
    have hz : ∏ j, part L (μ j) (q j) (x j) (d j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
    rw [hz, zero_mul]
  simp

theorem joint_upper : joint L μ q ≤ ∏ i, mass L (μ i) (q i) := by
  have : Nonempty (J → (I → D) → Ball) := ⟨fun _ _ => neutral⟩
  apply ciSup_le
  intro f
  rw [compress L μ q f]
  unfold mass
  rw [Fintype.prod_sum (fun i d => ‖amplitude L (μ i) (q i) d‖)]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro d _
  have he : ‖response f d‖ ≤ 1 := by
    rw [response, norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j _ => (f j _).property)
  rw [norm_mul]
  refine (mul_le_of_le_one_right (norm_nonneg _) he).trans_eq ?_
  exact norm_prod _ _

theorem value_le_mass (ν : Law X) (Z : X → Circle) :
    value L ν Z ≤ mass L ν Z := by
  have h₁ := lower L (fun _ : Unit => ν) (fun _ => Z)
  have h₂ := joint_upper L (fun _ : Unit => ν) (fun _ => Z)
  simpa using h₁.trans h₂

end OrderedPhases.Power.Fibers
