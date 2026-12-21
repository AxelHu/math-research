import CutOverlaps.Horizons

/-!
# Conditional estimates on any visible event

The factor on the right is the mass of the outside event. Varying it
over the history gives a conditional probability bound simultaneously
for all legal tests at each length.
-/

noncomputable section
open MeasureTheory Finset
namespace CutOverlaps

variable {Ω α β : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m : ℕ → MeasurableSpace Ω}
    {X : ℕ → Ω → α} {F : ℕ → Ω → ℝ}
    [Fintype α] [DecidableEq α] [Fintype β]

theorem Record.on_event (h : Record m X F m₀) {G W : Set Ω}
    (hw : MeasurableSet[m 0] W)
    {V : Ω → β} (hv : ∀ v, MeasurableSet[m 0] {x | V x = v})
    {n : ℕ} {p : β → ℕ → α → ℝ} (hn : ∀ v i a, 0 ≤ p v i a)
    (hs : ∀ v (i : Fin n), ∑ a, p v i a = 1)
    (hp : ∀ i, i < n → ∀ a, ∀ᵐ x ∂μ,
      μ[({z | X i z = a} : Set Ω).indicator (fun _ => (1:ℝ)) | m i] x ≤
        Real.exp (F i x) * p (V x) i a)
    {E : β → Finset (Fin n → α)}
    {q : α → ℝ} (hq : ∀ x, 0 ≤ q x) (h1 : ∑ x, q x = 1)
    {c r δ : ℝ} (hc : 0 ≤ c) (hd0 : 0 ≤ δ)
    (ht : 0 ≤ 1-δ+δ*r) (hu : 1-δ+δ*r ≤ Real.exp (-(4*c)))
    {marked : β → Finset (Fin n)} (test : ∀ v, Tested (E v) (marked v) q r)
    (many : ∀ v, 3*n ≤ 4*(marked v).card)
    (enough : ∀ x ∈ G, ∃ good : Finset (Fin n), 3*n ≤ 4*good.card ∧
      ∀ i ∈ good, ∀ a, δ*q a ≤ p (V x) i a)
    (hg : ∀ x ∈ G, (∑ i ∈ range n, F i x) ≤ n*c) :
    μ.real (W ∩ {x | (fun i : Fin n => X i x) ∈ E (V x)} ∩ G) ≤
      μ.real W * Real.exp (-(n*c)) := by
  let D := fun v => W ∩ {x | V x = v}
  let U := fun v => D v ∩ {x | (fun i : Fin n => X i x) ∈ E v} ∩ G
  have seen (v : β) : MeasurableSet[m 0] (D v) := hw.inter (hv v)
  have part : ∑ v, μ.real (D v) = μ.real W := by
    have disj : Pairwise (Function.onFun Disjoint D) := by
      intro u v huv
      exact Set.disjoint_left.mpr (fun x xu xv =>
        huv ((show V x = u from xu.2).symm.trans xv.2))
    rw [← measureReal_iUnion_fintype disj (fun v => h.full 0 _ (seen v))]
    have all : (⋃ v, D v) = W := by
      ext x
      exact ⟨fun hx => (Set.mem_iUnion.mp hx).elim (fun _ h => h.1),
        fun hw' => Set.mem_iUnion.mpr ⟨V x,hw',rfl⟩⟩
    rw [all]
  have single (v : β) : μ.real (U v) ≤ μ.real (D v) * Real.exp (-(n*c)) := by
    by_cases exists_v : (D v ∩ G).Nonempty
    · obtain ⟨x,d,g⟩ := exists_v
      obtain ⟨good,size,low⟩ := enough x g
      rw [show V x = v from d.2] at low
      refine h.context (seen v) (hn v) (hs v) ?_ hq h1 hc hd0 ht hu (test v) (many v)
        size low hg
      intro i hi a
      filter_upwards [hp i hi a] with z hz
      intro e
      rwa [show V z = v from e.2] at hz
    · have empty : U v = ∅ := Set.eq_empty_of_forall_notMem fun x u =>
        exists_v ⟨x,u.1.1,u.2⟩
      rw [empty,measureReal_empty]
      exact mul_nonneg measureReal_nonneg (Real.exp_pos _).le
  have cover : W ∩ {x | (fun i : Fin n => X i x) ∈ E (V x)} ∩ G ⊆ ⋃ v ∈ univ, U v := by
    intro x hx
    exact Set.mem_iUnion₂.mpr ⟨V x,mem_univ _,⟨⟨hx.1.1,rfl⟩,hx.1.2⟩,hx.2⟩
  refine (measureReal_mono cover (measure_ne_top μ _)).trans
    ((measureReal_biUnion_finset_le univ U).trans
      ((sum_le_sum fun v _ => single v).trans_eq ?_))
  rw [← sum_mul,part]

end CutOverlaps
