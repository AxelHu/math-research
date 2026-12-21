import CutOverlaps.RegularSystem

/-! One common compact enlargement for a finite system.
We check a strict distance inequality near each pair of points
and use the tube lemma on the square of the compact core. -/

noncomputable section
open Set Filter Topology
open scoped NNReal
namespace CutOverlaps.Components

variable {A 𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {f : 𝕜 → 𝕜} {x y a : 𝕜}

theorem strict_pairs (dx : HasStrictDerivAt f a x) (small : ‖a‖ < 1)
    (dy : ContinuousAt f y) (less : x ≠ y → dist (f x) (f y) < dist x y) :
    ∀ᶠ z : 𝕜 × 𝕜 in 𝓝 (x,y), z.1 ≠ z.2 → dist (f z.1) (f z.2) < dist z.1 z.2 := by
  by_cases eq : x = y
  · subst y
    have lt : ‖a‖₊ < (1:ℝ≥0) := by
      apply NNReal.coe_lt_coe.mp
      exact small
    obtain ⟨K,lower,upper⟩ := exists_between lt
    obtain ⟨V,near,lip⟩ := dx.hasStrictFDerivAt.exists_lipschitzOnWith_of_nnnorm_lt K
      ((ContinuousLinearMap.nnnorm_toSpanSingleton (𝕜 := 𝕜) a).trans_lt lower)
    have hit : ∀ᶠ z in 𝓝 x, z ∈ V := near
    filter_upwards [(continuous_fst.tendsto (x,x)).eventually hit,
      (continuous_snd.tendsto (x,x)).eventually hit] with z hz hw
    intro ne
    exact (lip.dist_le_mul _ hz _ hw).trans_lt
      (mul_lt_of_lt_one_left (dist_pos.mpr ne) (NNReal.coe_lt_coe.mpr upper))
  have d : ContinuousAt (fun z : 𝕜 × 𝕜 => dist (f z.1) (f z.2)) (x,y) :=
    (dx.hasDerivAt.continuousAt.comp continuousAt_fst).dist (dy.comp continuousAt_snd)
  have base : ContinuousAt (fun z : 𝕜 × 𝕜 => dist z.1 z.2) (x,y) :=
    continuousAt_fst.dist continuousAt_snd
  exact (d.eventually_lt base (less eq)).mono fun _ h _ => h

variable [Finite A] [LocallyCompactSpace 𝕜] {g : A → 𝕜 → 𝕜} {I Ω : Set 𝕜}

theorem enlarge (compact : IsCompact I) (openΩ : IsOpen Ω) (sub : I ⊆ Ω)
    (forward : ∀ a, MapsTo (g a) I (interior I))
    (strict : ∀ a, ∀ x ∈ I, ∀ y ∈ I, x ≠ y → dist (g a x) (g a y) < dist x y)
    (small : ∀ a, ∀ x ∈ I, ‖deriv (g a) x‖ < 1)
    (inj : ∀ a, InjOn (g a) Ω) (reg : ∀ a, Nonsingular (g a) Ω) :
    ∃ J ⊆ Ω, RegularSystem g I J := by
  let E := {z : 𝕜 × 𝕜 | z.1 ∈ Ω ∧ ∀ a, g a z.1 ∈ I ∧
    (z.1 ≠ z.2 → dist (g a z.1) (g a z.2) < dist z.1 z.2)}
  have incl : I ×ˢ I ⊆ interior E := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    have first : ∀ᶠ z : 𝕜 × 𝕜 in 𝓝 (x,y), z.1 ∈ Ω :=
      (continuous_fst.tendsto (x,y)) (openΩ.mem_nhds (sub hx))
    apply mem_interior_iff_mem_nhds.mpr
    refine first.and (eventually_all.mpr fun a => ?_)
    obtain ⟨d,_,dx⟩ := reg a x (sub hx)
    obtain ⟨_,_,dy⟩ := reg a y (sub hy)
    have lt : ‖d‖ < 1 := by rw [←dx.hasDerivAt.deriv]; exact small a _ hx
    have maps : ∀ᶠ z : 𝕜 × 𝕜 in 𝓝 (x,y), g a z.1 ∈ I :=
      (dx.hasDerivAt.continuousAt.tendsto.comp (continuous_fst.tendsto (x,y)))
        (mem_interior_iff_mem_nhds.mp (forward a hx))
    exact maps.and (strict_pairs dx lt dy.hasDerivAt.continuousAt (strict a x hx y hy))
  obtain ⟨V,W,hV,hW,iV,iW,valid⟩ :=
    generalized_tube_lemma compact compact isOpen_interior incl
  obtain ⟨J,cJ,iJ,smallJ⟩ := exists_compact_between compact (hV.inter hW) (subset_inter iV iW)
  have all (x : 𝕜) (hx : x ∈ J) (y : 𝕜) (hy : y ∈ J) : (x,y) ∈ E :=
    interior_subset (valid ⟨(smallJ hx).1,(smallJ hy).2⟩)
  have inside : J ⊆ Ω := fun x hx => (all x hx x hx).1
  exact ⟨J,inside,cJ,iJ,fun a x hx => ((all x hx x hx).2 a).1,
    fun a x hx y hy => ((all x hx y hy).2 a).2,fun a => (inj a).mono inside,
    fun a x hx => reg a x (inside hx)⟩

end CutOverlaps.Components
