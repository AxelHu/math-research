import CutOverlaps.FreePrefix

/-! The sampled H block is read at position b in the actual experiment.
Its law is unchanged by the two endpoint splices. -/

noncomputable section
open Set MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Avoid
open Grid

variable {A ι : Type*} [MeasurableSpace A] {b m : ℕ}

def initial (m : ℕ) (x : Future A) : Word A m := fun i => x i.val

theorem measurable_initial (m : ℕ) : Measurable (initial (A := A) m) :=
  measurable_pi_lambda _ fun _ => measurable_pi_apply _

theorem experiment_initial (p : Process A) (ν : Measure (Future A)) [IsProbabilityMeasure ν]
    (b : ℕ) {T : Set (Word A m)} (mT : MeasurableSet T) :
    experiment p b ν (block b m ⁻¹' T) = ν (initial m ⁻¹' T) := by
  have h : later b (block (A := A) b m ⁻¹' T) := by
    intro x y eq
    have same : block b m x = block b m y := by
      funext i
      apply eq
      omega
    change block b m x ∈ T ↔ block b m y ∈ T
    rw [same]
  have eq : attach b ⁻¹' (block b m ⁻¹' T) = univ ×ˢ (initial m ⁻¹' T) := by
    ext ⟨x,y⟩
    change block b m (attach b (x,y)) ∈ T ↔ x ∈ univ ∧ initial m y ∈ T
    have same : block b m (attach b (x,y)) = initial m y := by
      funext i
      have e : ¬ (b:ℤ) + i.val < b := by omega
      simp only [block,attach,initial,e,if_false,add_sub_cancel_left,Int.toNat_natCast]
    rw [same]
    simp
  rw [h.mass (measurable_block b m mT),right,
    Measure.map_apply (measurable_attach b) (measurable_block b m mT),eq,
    Measure.prod_prod,measure_univ,one_mul]

theorem selected_initial (p : Process A) {c : ι → ℕ → ℤ} {R : ι → Set (Path A)}
    {j : ι} {k : ℕ} (cuts : FirstCut (c j) m (k+1))
    (mass : 0 < (p.reference (c j) (k+1)).real (R j))
    (hR : MeasurableSet (R j)) (tail : later m (R j))
    {T : Set (Word A m)} (mT : MeasurableSet T) :
    (selected p c (k+1) R j).real (initial m ⁻¹' T) =
      p.law.real (block 0 m ⁻¹' T) := by
  let μ := p.reference (c j) (k+1)
  have eq : future ⁻¹' (initial m ⁻¹' T) = block 0 m ⁻¹' T := by
    have same : initial (A := A) m ∘ future = block 0 m := by
      funext x i
      simp [initial,future,block]
    rw [←preimage_comp,same]
  have fact : (selected p c (k+1) R j).real (initial m ⁻¹' T) * μ.real (R j) =
      μ.real (R j ∩ (future ⁻¹' (initial m ⁻¹' T))) := by
    rw [selected,measureReal_def,Measure.map_apply measurable_future (measurable_initial m mT),
      measureReal_def,←ENNReal.toReal_mul,measureReal_def]
    exact congrArg ENNReal.toReal (cond_mul_eq_inter hR _ μ)
  unfold μ at fact
  apply mul_right_cancel₀ mass.ne'
  rw [fact,eq,measureReal_def,free_prefix p mT k cuts hR tail,
    ENNReal.toReal_mul,mul_comm]
  rfl

end CutOverlaps.Avoid
