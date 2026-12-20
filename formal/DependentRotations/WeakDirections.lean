import DependentRotations.WeakMatrixShort

/-!
# Limiting directions of nonzero displacements
-/

noncomputable section
namespace DependentRotations.Mixing
open Filter Topology

variable {V I : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {f : I → V} {X : V}

def limitDirections (f : I → V) : Set V :=
  {X | ∀ ε : ℝ, 0 < ε → ∃ i : I,
    0 < ‖f i‖ ∧ ‖f i‖ < ε ∧ ‖unitDirection (f i) - X‖ < ε}

theorem limitDirection_norm (h : X ∈ limitDirections f) : ‖X‖ = 1 := by
  by_contra he
  have hε := abs_pos.mpr (sub_ne_zero.mpr he)
  obtain ⟨i,hi,_,ht⟩ := h _ hε
  have hh := abs_norm_sub_norm_le X (unitDirection (f i))
  rw [unitDirection_norm hi,norm_sub_rev] at hh
  exact ht.not_ge hh

theorem subseq_limitDirection [ProperSpace V] (u : ℕ → I)
    (hp : ∀ i, 0 < ‖f (u i)‖) (ht : Tendsto (fun i => ‖f (u i)‖) atTop (𝓝 0)) :
    ∃ X ∈ limitDirections f, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun i => unitDirection (f (u (φ i)))) atTop (𝓝 X) := by
  have hs (i : ℕ) : unitDirection (f (u i)) ∈ Metric.sphere (0 : V) 1 := by
    rw [Metric.mem_sphere,dist_zero_right,unitDirection_norm (hp i)]
  obtain ⟨X,_,φ,hφ,hX⟩ := (isCompact_sphere (0 : V) 1).tendsto_subseq hs
  refine ⟨X,?_,φ,hφ,hX⟩
  intro ε he
  obtain ⟨i,hi,hj⟩ := (((tendsto_order.mp (ht.comp hφ.tendsto_atTop)).2 _ he).and
    ((Metric.tendsto_nhds.mp hX) _ he)).exists
  exact ⟨u (φ i),hp _,hi,by simpa only [Function.comp_apply,dist_eq_norm] using hj⟩

theorem annihilator_small [ProperSpace V] {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (Q : V →L[ℝ] W) (hQ : ∀ X ∈ limitDirections f, Q X = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ i : I, ‖f i‖ ≤ η → ‖Q (f i)‖ ≤ ε * ‖f i‖ := by
  by_contra! h
  obtain ⟨r,_,hr,hr'⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose u hu hv using fun j => h _ (hr j)
  have hp (j : ℕ) : 0 < ‖f (u j)‖ := norm_pos_iff.mpr (by
    intro he
    simpa [he] using hv j)
  have ht := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr'
    (fun j => (hp j).le) hu
  obtain ⟨X,hX,φ,_,hφ⟩ := subseq_limitDirection u hp ht
  have hc := ((Q.continuous.tendsto X).comp hφ).norm
  rw [hQ X hX,norm_zero] at hc
  obtain ⟨j,hj⟩ := ((tendsto_order.mp hc).2 _ hε).exists
  change ‖Q (unitDirection (f (u (φ j))))‖ < ε at hj
  rw [unitDirection,map_smul,norm_smul,Real.norm_of_nonneg (by positivity),
    inv_mul_lt_iff₀ (hp _),mul_comm] at hj
  exact (hv _).not_ge hj.le

end DependentRotations.Mixing
