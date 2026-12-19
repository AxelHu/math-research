import MovingExceptions.VelocityMap
import MovingExceptions.Variations

/-! From actual differentiable curves to the estimate on the dimension
of their tangent space. The count has no hypothesis on dimensions of
parameter strata other than the motion or rank obstruction itself. -/
namespace MovingExceptions

open Module Submodule
variable {ι W K E : Type*} [Fintype ι]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [Field K] [Algebra ℝ K] [AddCommGroup E] [Module K E] [Module ℝ E]
  [IsScalarTower ℝ K E] [FiniteDimensional K E]

noncomputable def preRows (D : W →ₗ[ℝ] E) (V : Submodule K E) : Submodule ℝ W :=
  (V.restrictScalars ℝ).comap D

def Defect (K : Type*) [Field K] [Algebra ℝ K] [Module K E] [IsScalarTower ℝ K E]
    (D : W →ₗ[ℝ] E) (a : ι → W) (J : Submodule ℝ (ι → W)) : Prop :=
  finrank K (rowSpace K D a) < Fintype.card ι ∨
    ∃ c : ι → K, combine D c a ≠ 0 ∧ ∀ b : J, combine D c b.val ∈ rowSpace K D a

theorem moving_row_estimate
    (closed : ∀ x : K, IsIntegral ℝ x → ∃ y : ℝ, algebraMap ℝ K y = x)
    (D : W →ₗ[ℝ] E) (a : ι → W) (J : Submodule ℝ (ι → W))
    (vel : ∀ b : J, AdmissibleVelocity K D a b.val)
    (bad : Defect K D a J) :
    let V := rowSpace K D a
    let z := finrank ℝ (preRows D V)
    ∃ U : Submodule K E, U ≤ V ∧ finrank K V - finrank K U < Fintype.card ι ∧
      finrank ℝ J + z ≤ Fintype.card ι * z +
        (finrank K V - finrank K U) * (finrank ℝ W - z + 1) + finrank ℝ (preRows D U) := by
  intro V z
  let Z := preRows D V
  obtain ⟨r,hr⟩ := row_section (K := K) D a
  let f := velocityMap D a J r
  let U := V ⊓ ⨅ b : J, (f b).ker
  have huv : U ≤ V := inf_le_left
  have common (x) (hx : x ∈ V) : x ∈ U ↔ ∀ b : J, f b x = 0 := by
    simp only [U,mem_inf,hx,true_and,mem_iInf,LinearMap.mem_ker]
  have hsize : finrank K V ≤ Fintype.card ι := by
    let A := Fintype.linearCombination K (fun i => D (a i))
    have he : A.range = V := Fintype.range_linearCombination K _
    rw [← he]
    have h := A.finrank_range_add_finrank_ker
    rw [finrank_pi] at h
    omega
  have hp : finrank K V - finrank K U < Fintype.card ι := by
    rcases bad with h | ⟨c,hc,hj⟩
    · exact lt_of_le_of_lt (Nat.sub_le _ _) h
    have hu : combine D c a ∈ U := by
      apply (common _ (combine_mem D c a)).mpr
      intro b
      rw [show f = velocityMap D a J r from rfl,velocity_on_rows D a J r hr b (vel b)]
      exact (Submodule.Quotient.mk_eq_zero V).mpr (hj b)
    have hpos : 0 < finrank K U := finrank_pos_iff.mpr
      ⟨⟨_,hu⟩,0,fun he => hc (congrArg Subtype.val he)⟩
    have hle := finrank_mono huv
    omega
  refine ⟨U,huv,hp,?_⟩
  let L : W →ₗ[ℝ] E ⧸ V := (V.mkQ.restrictScalars ℝ).comp D
  have hl : L.ker = Z := by
    unfold L
    rw [LinearMap.ker_comp,LinearMap.ker_restrictScalars,ker_mkQ]
    rfl
  have hB : finrank ℝ L.range = finrank ℝ W - z := by
    have h := L.finrank_range_add_finrank_ker
    rw [hl] at h
    exact Nat.eq_sub_of_add_eq h
  have hc (b : J) (i) : f b (D (a i)) = V.mkQ (D (b.val i)) :=
    velocity_single D a J r hr b (vel b) i
  have hrow (i) : a i ∈ Z := subset_span (Set.mem_range_self i)
  have hz (b : J) (h : f b = 0) (i) : b.val i ∈ Z := by
    change D (b.val i) ∈ V
    exact (Submodule.Quotient.mk_eq_zero V).mp ((hc b i).symm.trans (by rw [h]; rfl))
  have hright (b : J) (h : ∀ x ∈ Z, f b (D x) = 0) : f b = 0 := by
    have hh (i) : D (b.val i) ∈ V :=
      (Submodule.Quotient.mk_eq_zero V).mp ((hc b i).symm.trans (h _ (hrow i)))
    ext x
    apply (Submodule.Quotient.mk_eq_zero V).mpr
    exact V.sum_mem fun i _ => V.smul_mem (r x i) (hh i)
  have him (b : J) (x) (hx : x ∈ Z) : f b (D x) ∈ L.range := by
    obtain ⟨y,hy⟩ := (vel b).lift (r (D x)) x (hr (D x) hx).symm
    exact ⟨y,(Submodule.Quotient.eq V).mpr hy⟩
  rw [← hB]
  exact variation_count closed L.range U V huv D Z (preRows D U)
    (fun _ => Iff.rfl) (fun _ => Iff.rfl) J f hz common hright him

end MovingExceptions
