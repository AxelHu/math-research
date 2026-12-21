import CutOverlaps.WitnessCost

/-! A family of first-return section tests, one per list of
alternative target spellings. A pointwise covering by their true
window events implies the ambiguity probability bound, without
selecting a measurable witness. -/

noncomputable section
open MeasureTheory Set MobiusOverlaps.Cuts
namespace CutOverlaps

abbrev Alternatives (A : Type*) (n t : ℕ) := Fin (t+2) → Word A n

structure ReturnSections (A α β : Type*) [Fintype α] [DecidableEq α]
    (n a K : ℕ) (q : α → ℝ) (r : ℝ) where
  test : ∀ t, Alternatives A n t →
    (Fin (slots a K t) → β) → Finset (Fin (slots a K t) → α)
  sections : ∀ t w v, Tested (test t w v) (guardSlots a K t) q r

namespace ReturnSections

variable {A α β : Type*} [MeasurableSpace A] [Fintype α] [DecidableEq α]
    {n a h K : ℕ} {q : α → ℝ} {r c : ℝ}
    (F : ReturnSections A α β n a K q r)
    (X : Path A → α) (V : Path A → β)

def accepts (h t : ℕ) (w : Alternatives A n t) : Set (Path A) :=
  {x | window (shift h) X (slots a K t) x ∈ F.test t w
    (window (shift h) V (slots a K t) x)}

def covers (h : ℕ) (j : ℤ) (R : Finset ℕ) (D : Set (Path A)) : Prop :=
  ∀ x ∈ D, ∃ t ∈ R, ∃ w, shift j x ∈ F.accepts X V h t w

variable [Fintype A] [Nonempty A] (p : Process A) {G : Set (Path A)}

omit [MeasurableSpace A] [Nonempty A] in
theorem count (t : ℕ) :
    Fintype.card (Alternatives A n t) = (Fintype.card A ^ n)^(t+2) := by
  simp [Alternatives,Word]

omit [Nonempty A] in
theorem at_length (hk : 8 ≤ K)
    (common : AllTests p.law (shift h) X V G q r c) (t : ℕ) :
    p.law.real (⋃ w, F.accepts X V h t w ∩ G) ≤
      ((Fintype.card A:ℝ)^n)^(t+2) * Real.exp (-((slots a K t:ℝ)*c)) := by
  refine (measureReal_iUnion_fintype_le (fun w => F.accepts X V h t w ∩ G)).trans ?_
  calc
    _ ≤ ∑ _ : Alternatives A n t, Real.exp (-((slots a K t:ℝ)*c)) :=
      Finset.sum_le_sum fun w _ => common _ (F.test t w) (fun _ => guardSlots a K t)
        (F.sections t w) (fun _ => guardSlots_many _ _ hk)
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,count,nsmul_eq_mul]; push_cast; rfl

theorem probability (hk : 8 ≤ K) (hn : 0 < n) (na : n = a*h)
    (hc : 0 ≤ c) (strong : rateEnough (Fintype.card A) h K c)
    (common : AllTests p.law (shift h) X V G q r c)
    {j : ℤ} {R : Finset ℕ} {D : Set (Path A)} (cover : F.covers X V h j R D) :
    p.law.real (D ∩ (shift j ⁻¹' G)) ≤ ambiguityBudget (Fintype.card A) n := by
  let S := fun t => ⋃ w, F.accepts X V h t w ∩ G
  have sub : D ∩ (shift j ⁻¹' G) ⊆ shift j ⁻¹' (⋃ t ∈ R, S t) := by
    intro x hx
    obtain ⟨t,ht,w,hw⟩ := cover x hx.1
    exact mem_iUnion₂.mpr ⟨t,ht,mem_iUnion.mpr ⟨w,hw,hx.2⟩⟩
  have stat : p.law.real (shift j ⁻¹' (⋃ t ∈ R, S t)) ≤ p.law.real (⋃ t ∈ R, S t) := by
    have u := Measure.le_map_apply (μ := p.law) (measurable_shift j).aemeasurable
      (⋃ t ∈ R, S t)
    rw [p.stationary] at u
    exact ENNReal.toReal_mono (measure_ne_top _ _) u
  refine (measureReal_mono sub).trans (stat.trans ((measureReal_biUnion_finset_le R S).trans ?_))
  exact (Finset.sum_le_sum (s := R) (fun t _ => F.at_length X V p hk common t)).trans
    (sum_tests Fintype.card_pos hn na hc strong R)

end ReturnSections
end CutOverlaps
