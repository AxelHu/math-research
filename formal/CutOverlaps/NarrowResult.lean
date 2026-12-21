import CutOverlaps.NarrowStart

/-! The final cells distinguish every observed value
of a finite tuple. Distinct indices giving the same value
need never be separated. -/

noncomputable section
open Set MeasureTheory Filter Topology
namespace CutOverlaps.Dictionary.Narrow
open Cells

variable {Ω I : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Finite Ω]
    {μ : Measure Ω} {X Y : Cells Ω}
    {P : Set Ω → Prop} {f : I → Ω → ℝ} {F : ℕ → Bill Ω}

theorem settled (X Y : Cells Ω) (μ : Measure Ω) (C : Set Ω)
    (h : ∀ x ∈ C, ∀ y ∈ C, y ∈ X.atPoint x) :
    entropy μ C X Y = 0 := by
  rw [entropy]
  suffices ∀ x ∈ C, score μ C X Y x = 0 by
    rw [setIntegral_congr_fun (Set.toFinite C).measurableSet
      (show EqOn _ (fun _ => (0:ℝ)) C from this),integral_zero]
  intro x hx
  have e : C ∩ (Y.pair X).atPoint x = C ∩ Y.atPoint x :=
    subset_antisymm (fun _ m => ⟨m.1,m.2.1⟩) (fun y m => ⟨m.1,m.2,h x hx y m.1⟩)
  rw [score,pointCost,pointCost,e,sub_self]

omit [MeasurableSingletonClass Ω] in
theorem distinguishes (read : ∀ x y, (∀ i, f i x = f i y) → y ∈ X.atPoint x) :
    ∀ᶠ n : ℕ in atTop, ∀ C : Set Ω, fits f (size n) C →
      ∀ x ∈ C, ∀ y ∈ C, y ∈ X.atPoint x := by
  have h : Tendsto size atTop (𝓝 0) := by
    simpa only [size,zero_div] using Ball.periods_zero.div_const 4
  have separate : ∀ᶠ n : ℕ in atTop, ∀ x y : Ω,
      (∀ i, |f i x - f i y| ≤ size n) → y ∈ X.atPoint x := by
    refine eventually_all.mpr fun x => eventually_all.mpr fun y => ?_
    by_cases eq : ∀ i, f i x = f i y
    · exact Eventually.of_forall fun _ _ => read x y eq
    obtain ⟨i,ne⟩ := not_forall.mp eq
    filter_upwards [h.eventually (gt_mem_nhds (abs_pos.mpr (sub_ne_zero.mpr ne)))]
      with n low
    exact fun bounds => (low.not_ge (bounds i)).elim
  filter_upwards [separate] with n fine
  intro C box x hx y hy
  apply fine x y
  intro i
  obtain ⟨a,h⟩ := box i
  obtain ⟨u,v⟩ := h x hx
  obtain ⟨w,z⟩ := h y hy
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem adaptive [Fintype I] [IsFiniteMeasure μ]
    (read : ∀ x y, (∀ i, f i x = f i y) → y ∈ X.atPoint x)
    (stable : Stable P f) (cuts : ∀ n, Cuts μ Y P f (size n) (F n))
    (ok : P univ) (box : fits f 2 univ) :
    ∀ᶠ n : ℕ in atTop, entropy μ univ X Y ≤
      (2*Fintype.card I * ∑ h ∈ Finset.range n, F h univ) +
      3*Fintype.card I*μ.real univ := by
  filter_upwards [distinguishes read] with n last
  exact account stable cuts n (fun C _ side => settled X Y μ C (last C side)) ok box

end CutOverlaps.Dictionary.Narrow
