import CutOverlaps.PlaceSelectActionSpells

noncomputable section
open Set Filter Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect

open scoped ComplexConjugate Pointwise
namespace Projective

open History History.Sets RealMultipliers Topology

variable {A : Type*} {Ω K : Set ℂ} {f : A → ℂ → ℂ} {F : OpenFamily Ω f}
    {x y : ℂ} {M N : Mat} {a b : Function.End Ω} {G : Finset Mat} {n : ℕ}

variable {E : Finset (Function.End Ω)} {X : Function.End Ω → Mat} {D : ℝ} [Fintype A]

theorem Lift.not_real (l : Lift M a) (ha : a ∈ level F n)
    (pn : 0 < n) (bad : (M.trace^2).im ≠ 0) (i : a ∈ E) :
    ¬ AllReal Ω (family E) := by
  obtain ⟨w,h,rfl⟩ := (mem_level F).mp ha
  have ne : w ≠ [] := by intro e; simp [e] at h; omega
  obtain ⟨y,hy,e⟩ := (F.fixed_point w ne).1.exists
  have fixed := (read_word F w hy).trans e
  apply Chosen.nonreal_letter _ i hy fixed
  rw [l.derivative F.op hy]
  exact factor_im l.one (l.fixed hy fixed) bad

theorem chosen (l : Lift M a) (m : ∀ i ∈ E, Lift (X i) i)
    (free : PlaceSelect.Free X E M) (pn : 0 < n)
    (sub : append E a ⊆ level F n) (i j : ↥E)
    (sep : Independent (X i*M) (X j*M)) (angle : D = 2 → ((X i*M).trace^2).im ≠ 0) :
    Chosen (append E a) D := by
  have x : i.val*a ∈ append E a := Finset.mem_image_of_mem _ i.property
  have y : j.val*a ∈ append E a := Finset.mem_image_of_mem _ j.property
  have pi := (m i i.property).mul l
  have pj := (m j j.property).mul l
  obtain ⟨o,ho⟩ := F.conn.nonempty
  constructor
  · exact ⟨_,x⟩
  · exact lifted_free (infinite_of_mem_nhds o (F.op.mem_nhds ho)) l m free
  · intro z hz
    by_contra! h
    exact sep _ (ray_ne z) _ _ (pi.coefficient hz (h _ x)) (pj.coefficient hz (h _ y))
  exact fun d => pi.not_real (sub x) pn (angle d) x

end Projective

end CutOverlaps.PlaceSelect
