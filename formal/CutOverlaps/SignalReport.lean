import CutOverlaps.SignalStages

/-! A finite, quantitative assertion on the original probability
space. Only the sum of the individual observation costs occurs
on the right. The tests need no union bound over spellings. -/

noncomputable section
open Set MeasureTheory
open scoped Classical
namespace CutOverlaps.Signal.Copies
open Cells Components

variable {Ω M J : Type*} [MeasurableSpace Ω] [MetricSpace M]
    {μ : Measure Ω} {X R : Cells Ω} (q : Copies μ X J)
    {O : J → Cells Ω} {F : Ω → M} {β ε s d target t : ℝ} {m : ℕ}

omit [MetricSpace M] in
theorem base_lists (J : Type*) (full : Lists X R m) :
    Lists (base J X) (base J R) m := by
  intro z
  obtain ⟨T,size,all⟩ := full z.1
  exact ⟨T.image (fun U => Prod.fst ⁻¹' U),Finset.card_image_le.trans size,
    fun y hy => Finset.mem_image.mpr ⟨_,all y.1 hy,rfl⟩⟩

variable [Fintype J] [IsProbabilityMeasure μ] [Nonempty Ω]

theorem report (h : X.refines R) (known : Knows X F) (initial : Resolves R F s)
    (test : q.Stages O R F s target d β ε)
    (ps : 0 ≤ s) (pg : 0 ≤ target) (pd : 0 < d) (ld : d ≤ 1)
    (pt : 0 < t) (pb : 0 < β) (pm : 0 < m) (full : Lists X R m)
    (low : ε ≤ tolerance t / 2) (k : ℕ) (endAt : s*d^k ≤ target) :
    ∃ Y : Cells Ω, X.refines Y ∧ Y.refines R ∧ Resolves Y F target ∧
      entropy μ univ Y R ≤ k*(t+2+
        ((1+∑ i, cmi (q.site i) X (O i) R)/(β^(Fintype.card J)*t))*bits (1/m)) := by
  have ref : (base J X).refines (base J R) := read_refines measurable_fst h
  have observed : Knows (base J X) (F ∘ Prod.fst) :=
    fun x y hy => known x.1 y.1 hy
  have first : Resolves (base J R) (F ∘ Prod.fst) s :=
    fun x y hy => initial x.1 y.1 hy
  obtain ⟨P,left,right,precision,bill⟩ :=
    iterate ref observed first (q.bands test pb.le) ps pg pd ld pt
      (pow_pos pb _) pm (base_lists J full) low k
  rw [max_eq_left endAt] at precision
  obtain ⟨Y,spelled,finer,bound,same⟩ := descend q.origin (section_measurable J)
    (fun _ => rfl) left right (F := F) precision
  refine ⟨Y,spelled,finer,bound,same.le.trans (bill.trans ?_)⟩
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (add_le_add le_rfl (q.information h O))
      (mul_pos (pow_pos pb _) pt).le) (Grid.list_price_nonneg pm))

end CutOverlaps.Signal.Copies
