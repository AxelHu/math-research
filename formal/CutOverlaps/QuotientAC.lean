import CutOverlaps.QuotientInsert

/-! Absolute continuity under a fixed prefix, derived from
the original independent cut and a positive cylinder. This is
uniform over all measurable events of the coded point. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter
open scoped Classical RealInnerProductSpace Function
namespace CutOverlaps.Dictionary.Past.Quotient
open Transfer Packet Components Phase Dynamic
variable {A K : Type*} [Fintype K] [Fintype A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A] (p : Process A)
    {s : A → RatioMark K} {c : A → Space K}
    (r : ClockRange s) (norm : Layout.normalized s c)

def dependsOnPoint (S : Set (Path A)) :=
  ∀ x y, Natural.code r norm x = Natural.code r norm y → (x ∈ S ↔ y ∈ S)

omit [MeasurableSingletonClass A] [Nonempty A] [Fintype A] in
theorem depends_heavy (u : Axis K) (k : ℕ) (t : ℝ) :
    dependsOnPoint r norm (heavy p r norm u k t)ᶜ := by
  intro x y e
  simp only [heavy,localMass,sight,Set.mem_compl_iff,Set.mem_setOf_eq,e]

omit [Nonempty A] [Fintype A] [MeasurableSingletonClass A] in
theorem insertion_cost (f : Prefix A) {S : Set (Path A)}
    (meas : MeasurableSet S) (known : dependsOnPoint r norm S) :
    wordProb p (block 0 f.1 f.2) * p.law.real (insertWord f ⁻¹' S) ≤
      (joint p.law f.1).real S := by
  let U := MobiusOverlaps.Cuts.cylinder 0 (block 0 f.1 f.2)
  let V := insertWord f ⁻¹' S
  have incl : U ×ˢ (shift f.1 ⁻¹' V) ⊆ splice f.1 ⁻¹' S := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    exact (known _ _ (cut_insertion r norm f x y hx)).mpr hy
  have e := measureReal_mono (μ := p.law.prod p.law) incl
  rw [measureReal_prod_prod,shift_mass p _ (meas.preimage (insert_meas f))] at e
  conv_rhs => rw [measureReal_def,MobiusOverlaps.Cuts.joint,Measure.map_apply (measurable_splice _) meas]
  exact e

omit [Nonempty A] in
theorem prefix_ac (hp : p.Positive) (f : Prefix A) {η : ℝ} (pe : 0 < η) :
    ∃ b : ℝ, 0 < b ∧ ∀ S : Set (Path A), MeasurableSet S → dependsOnPoint r norm S →
      p.law.real S ≤ b → p.law.real (insertWord f ⁻¹' S) ≤ η := by
  have pos := p.cylinder_pos hp (block 0 f.1 f.2)
  obtain ⟨b,hb,h⟩ := (p.one_cut id).small (mul_pos pos pe)
  refine ⟨b,hb,?_⟩
  intro S ms point le
  apply le_of_mul_le_mul_left _ pos
  exact (insertion_cost p r norm f ms point).trans (h f.1 _ ms le).le

def pulled {I : Type*} (f : I → Prefix A) (S : Set (Path A)) :=
  ⋂ i, insertWord (f i) ⁻¹' S

omit [Nonempty A] [Fintype A] [MeasurableSingletonClass A] in
theorem pulled_meas {I : Type*} [Fintype I] (f : I → Prefix A) {S : Set (Path A)}
    (meas : MeasurableSet S) : MeasurableSet (pulled f S) :=
  MeasurableSet.iInter fun _ => meas.preimage (insert_meas _)

omit [Nonempty A] in
theorem pulled_large (hp : p.Positive) {I : Type*} [Fintype I] [Nonempty I]
    (f : I → Prefix A) :
    ∃ q : ℝ, 0 < q ∧ ∀ S : Set (Path A), MeasurableSet S → dependsOnPoint r norm Sᶜ →
      p.law.real Sᶜ ≤ q → 1/2 ≤ p.law.real (pulled f S) := by
  let N := (Fintype.card I:ℝ)
  have pn : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  choose b pos enough using
    (fun i => prefix_ac p r norm hp (f i) (show 0 < (1/2)/N by positivity))
  obtain ⟨q,pq,bound⟩ := smaller Finset.univ b pos
  refine ⟨q,pq,?_⟩
  intro S ms known h
  have each (i : I) (_ : i ∈ Finset.univ) : p.law.real (insertWord (f i) ⁻¹' Sᶜ) ≤ (1/2)/N :=
    enough i Sᶜ ms.compl known (h.trans (bound i (Finset.mem_univ i)))
  have out : p.law.real (pulled f S)ᶜ ≤ 1/2 := by
    have eq : (pulled f S)ᶜ = ⋃ i ∈ Finset.univ, insertWord (f i) ⁻¹' Sᶜ := by
      ext x
      simp [pulled]
    rw [eq]
    refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum each).trans_eq ?_)
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact mul_div_cancel₀ _ pn.ne'
  rw [probReal_compl_eq_one_sub (pulled_meas f ms)] at out
  linarith only [out]

end CutOverlaps.Dictionary.Past.Quotient
