module

public import OrderedFaces.Maximizer
public import OrderedFaces.Greedy

@[expose] public section

/-!
# Squared distance to a product of local phases

The one-input gap is exactly half of the minimum weighted squared
chord distance over corrections matching all integer relations.
-/

noncomputable section
namespace OrderedPhases.Power.Faces

variable {X J D : Type} [Fintype X] [Fintype J] [Fintype D] [DecidableEq D]
  (L : J → X → D) (μ : Law X) (q : X → Circle)

def energy (μ : Law X) (u : X → UnitAddCircle) : ℝ :=
  ∑ x, μ.mass x * delta (u x)^2

omit [DecidableEq D] [Fintype D] [Fintype J] in
private theorem energy_eq (u : X → UnitAddCircle) :
    energy μ u = 2 * (1 - (mean μ (fun x => (u x).toCircle)).re) :=
  chord_sum _ _

theorem eval_diff (t u : X → UnitAddCircle) (z : X → ℤ) :
    eval (t-u) z = eval t z - eval u z := by
  simp only [eval_apply, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]

theorem energy_lower (u : X → UnitAddCircle)
    (h : ∀ z ∈ relations L, eval u z = eval (angle ∘ q) z) :
    2 * (1 - value L μ q) ≤ energy μ u := by
  let a := (angle ∘ q) - u
  have hf : Factors L (fun x => (a x).toCircle) := by
    rw [factors_iff, local_iff]
    intro z hz
    simp only [LinearMap.mem_ker, Function.comp_def, angle_exp]
    change eval ((angle ∘ q) - u) z = 0
    rw [eval_diff, h z hz, sub_self]
  have hu (x : X) : q x * (a x).toCircle⁻¹ = (u x).toCircle := by
    simp [a, sub_eq_add_neg, AddCircle.toCircle_add, AddCircle.toCircle_neg, exp_angle,
      mul_comm]
  have hv := comparison L μ q hf
  simp only [hu] at hv
  rw [energy_eq]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left
    ((Complex.re_le_norm _).trans hv) _) (by norm_num)

theorem energy_min [Nonempty J] :
    ∃ u : X → UnitAddCircle, (∀ z ∈ relations L, eval u z = eval (angle ∘ q) z) ∧
      energy μ u = 2 * (1 - value L μ q) := by
  obtain ⟨v, hv⟩ := best L μ q
  let f (x : X) := ∏ j, (v j (L j x))⁻¹
  have hf : Factors L f := ⟨fun j d => (v j d)⁻¹, fun _ => rfl⟩
  have hl := (local_iff L _).mp ((factors_iff L f).mp hf)
  let u := (angle ∘ q) - (angle ∘ f)
  refine ⟨u, fun z hz => ?_, ?_⟩
  · have he : eval (angle ∘ f) z = 0 := hl hz
    rw [eval_diff, he, sub_zero]
  have he (x : X) : ((u x).toCircle : ℂ) = (q x : ℂ) * ∏ j, (v j (L j x) : ℂ) := by
    change (((angle (q x) - angle (f x)).toCircle) : ℂ) = _
    simp only [sub_eq_add_neg, AddCircle.toCircle_add, AddCircle.toCircle_neg,
      exp_angle, f, Finset.prod_inv_distrib, inv_inv, Circle.coe_mul]
    congr 1
    exact map_prod Circle.coeHom (fun j => v j (L j x)) Finset.univ
  have hm : mean μ (fun x => (u x).toCircle) = value L μ q := by
    simpa only [mean, he, mul_assoc] using hv
  rw [energy_eq, hm, Complex.ofReal_re]

end OrderedPhases.Power.Faces
