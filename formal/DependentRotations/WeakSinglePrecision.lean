import DependentRotations.WeakSinglePair

/-!
# A dimension-free exponent for equal-count nets
-/

noncomputable section
namespace DependentRotations.Mixing.Single

variable {K E α : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [DecidableEq α] {v : α → K}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (ρ : K →* (E ≃ₗᵢ[ℝ] E))

local notation "Target" => closedDerived K

def exponent : ℝ := Real.log 5 / Real.log (3/2)

theorem exponent_eq : netExponent 1 = exponent := by
  unfold netExponent exponent
  norm_num

def UniformCost (v : α → K) : Prop :=
  ∃ r m : ℕ, 0 < r ∧ ∀ ε : ℝ, 0 < ε → ε ≤ Real.exp (-1) →
    ∃ M : ℕ, (M:ℝ) ≤ 5 * m * (-Real.log ε)^exponent ∧
      ∀ b ≥ r, InitialNet Target v (rotationDist ρ) b M ε

theorem precision_of_open (hc : ∀ y, Continuous fun g : K => ρ g y)
    (ho : IsOpen (connectedComponent (1 : K)))
    (hv : Dense (Subgroup.closure (Set.range v) : Set K)) :
    UniformCost ρ v := by
  obtain ⟨A,η,hA,hη,hloc⟩ := derived_local_one hc
  obtain ⟨L,hL,hC,hη'⟩ := netTolerance_start (A+(1:ℕ)*(4*A+2)) hη
  have ht : Continuous (rotationOp ρ) :=
    continuous_rotationOp ρ (stdOrthonormalBasis ℝ E) (θ := id) hc
  obtain ⟨r,m,hr',hi⟩ := compact_initial_net (H := Target) (v := v) (d := rotationDist ρ)
    (componentDerived K).isClosed_topologicalClosure.isCompact
    (products_dense (A := Subgroup.connectedComponentOfOne K) ho
      (componentDerived K).le_topologicalClosure le_rfl hv)
    (fun _ => (ht.sub continuous_const).norm) (fun _ => (continuous_const.sub ht).norm)
    (rotation_bracket_distance ρ).diag (netTolerance_pos L 0)
  refine ⟨r,m,hr',fun ε he hu => ?_⟩
  have hl : 1/(1:ℝ) ≤ Real.log ε⁻¹ := by
    rw [Real.log_inv,div_one]
    have := Real.log_le_log he hu
    rw [Real.log_exp] at this
    linarith
  obtain ⟨n,herr,hlen⟩ := netCost 1 m hL zero_lt_one (inv_pos.mpr he) hl
  rw [Real.log_inv,mul_one (3/2:ℝ)] at hlen
  rw [Real.rpow_neg_one,inv_inv] at herr
  have hpow : (3/2:ℝ)^netExponent 1 = 5 := by
    simpa using (netExponent_pow 1 1).symm
  rw [hpow,exponent_eq] at hlen
  refine ⟨_,hlen,fun b hb g => ?_⟩
  obtain ⟨y,hy,hp⟩ := (hi b hb).series (rotation_bracket_distance ρ) hloc hA hL hη' hC n g
  exact ⟨y,hy.trans_le herr,hp⟩

variable [T2Space K]

theorem precision_of_kernel (hc : ∀ y, Continuous fun g : K => ρ g y)
    (hk : ρ.ker ≤ Subgroup.connectedComponentOfOne K)
    (hv : Dense (Subgroup.closure (Set.range v) : Set K)) : UniformCost ρ v :=
  precision_of_open ρ hc (open_component_of_kernel ρ hc hk) hv

theorem matrix_precision (hc : ∀ y, Continuous fun g : K => ρ g y)
    (hf : Function.Injective ρ) (hv : Dense (Subgroup.closure (Set.range v) : Set K)) :
    UniformCost ρ v :=
  precision_of_open ρ hc (open_component_of_rotation ρ hc hf) hv

end DependentRotations.Mixing.Single
