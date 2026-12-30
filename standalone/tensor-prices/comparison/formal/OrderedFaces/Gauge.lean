module

public import OrderedFaces.Results

@[expose] public section

/-!
# Changing phases by local factors on the observed support

The scalar value and its joint version are unchanged. No factor
identities are imposed on rows of mass zero.
-/

noncomputable section
namespace OrderedPhases.Power.Faces

variable {X J D I : Type} [Fintype X] [Fintype J]
  {L : J → X → D} {μ : Law X} {q r : X → Circle}

def Equivalent (L : J → X → D) (μ : Law X) (q r : X → Circle) : Prop :=
  ∃ v : J → D → Circle, ∀ x, μ.mass x ≠ 0 → q x = r x * ∏ j, v j (L j x)

theorem Equivalent.symm (h : Equivalent L μ q r) : Equivalent L μ r q := by
  obtain ⟨v, hv⟩ := h
  refine ⟨fun j d => (v j d)⁻¹, fun x hx => ?_⟩
  rw [Finset.prod_inv_distrib, hv x hx, mul_inv_cancel_right]

theorem Equivalent.le (h : Equivalent L μ q r) : value L μ q ≤ value L μ r := by
  have : Nonempty (J → D → Ball) := ⟨fun _ _ => neutral⟩
  obtain ⟨v, hv⟩ := h
  apply ciSup_le
  intro f
  let g (j : J) (d : D) : Ball :=
    ⟨(v j d : ℂ) * (f j d).val, by rw [norm_mul, Circle.norm_coe, one_mul]; exact (f j d).property⟩
  suffices he : payoff L μ q f = payoff L μ r g by
    rw [he]
    exact test_le _ _ _ _
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : μ.mass x = 0
  · simp [hx]
  have hp : ((∏ j, v j (L j x) : Circle) : ℂ) = ∏ j, (v j (L j x) : ℂ) :=
    map_prod Circle.coeHom (fun j => v j (L j x)) _
  rw [hv x hx, Circle.coe_mul, hp]
  simp only [g, Finset.prod_mul_distrib, mul_assoc]

theorem Equivalent.equal (h : Equivalent L μ q r) : value L μ q = value L μ r :=
  le_antisymm h.le h.symm.le

variable [Fintype I] [DecidableEq I] {ν : I → Law X} {a b : I → X → Circle}

theorem equivalent_joint (h : ∀ i, Equivalent L (ν i) (a i) (b i)) :
    joint L ν a = joint L ν b := by
  choose v hv using h
  apply Equivalent.equal
  refine ⟨fun j d => ∏ i, v i j (d i), fun x hx => ?_⟩
  have he (i : I) : (ν i).mass (x i) ≠ 0 :=
    fun h₀ => hx (Finset.prod_eq_zero (Finset.mem_univ i) h₀)
  simp only [jointPhase, jointReadouts, fun i => hv i (x i) (he i),
    Finset.prod_mul_distrib]
  rw [Finset.prod_comm]

end OrderedPhases.Power.Faces
