import ChainOptima.Positive.Ranks

/-! Finiteness of all the contact sets at a fixed nonzero center
in a space of dimension at most three. -/

noncomputable section
namespace ChainOptima.Positive

open Module
open scoped Classical

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {p : E} {S : Set E} {f g : E →ₗ[ℝ] ℝ}

def profiles (S : Set E) (p : E) : Set (Set E) :=
  {Z | ∃ f, Contact S p f ∧ Z = zeros S f}

theorem zeros_rigid (hs : zeros S f ⊆ zeros S g)
    (he : finrank ℝ (Submodule.span ℝ (zeros S f)) =
      finrank ℝ (Submodule.span ℝ (zeros S g))) : zeros S f = zeros S g := by
  have hsub : Submodule.span ℝ (zeros S f) ≤ LinearMap.ker f :=
    Submodule.span_le.mpr fun _ hx => LinearMap.mem_ker.mpr hx.2
  rw [Submodule.eq_of_le_of_finrank_le (Submodule.span_mono hs) he.ge] at hsub
  exact Set.Subset.antisymm hs fun _ hx =>
    ⟨hx.1,LinearMap.mem_ker.mp (hsub (Submodule.subset_span hx))⟩

theorem four_profiles (hd : finrank ℝ E ≤ 3) (hp : p ≠ 0)
    (hf : Contact S p f) (hg : Contact S p g)
    (hn : ¬ zeros S f ⊆ zeros S g) (hm : ¬ zeros S g ⊆ zeros S f) :
    profiles S p ⊆ (↑({S,zeros S f,zeros S g,zeros S f ∩ zeros S g} : Finset (Set E))) := by
  obtain ⟨x,hx,hx'⟩ := Set.not_subset.mp hn
  obtain ⟨y,hy,hy'⟩ := Set.not_subset.mp hm
  have gx : g x ≠ 0 := fun h => hx' ⟨hx.1,h⟩
  have fy : f y ≠ 0 := fun h => hy' ⟨hy.1,h⟩
  rintro Z ⟨h,hh,rfl⟩
  have he := fun {z : E} (hz : z ∈ S) =>
    pattern_three hd hp hf hg hh hx.1 hy.1 hx.2 gx fy hy.2 hz
  simp only [Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton]
  by_cases h1 : h y = 0
  · by_cases h2 : h x = 0
    · exact Or.inl (Set.Subset.antisymm (fun _ hz => hz.1)
        (fun _ hz => ⟨hz,(he hz).mpr ⟨.inl h1,.inl h2⟩⟩))
    right; right; left
    exact Set.Subset.antisymm (fun _ hz => ⟨hz.1,((he hz.1).mp hz.2).2.resolve_left h2⟩)
      (fun _ hz => ⟨hz.1,(he hz.1).mpr ⟨.inl h1,.inr hz.2⟩⟩)
  by_cases h2 : h x = 0
  · right; left
    exact Set.Subset.antisymm (fun _ hz => ⟨hz.1,((he hz.1).mp hz.2).1.resolve_left h1⟩)
      (fun _ hz => ⟨hz.1,(he hz.1).mpr ⟨.inr hz.2,.inl h2⟩⟩)
  right; right; right
  exact Set.Subset.antisymm (fun _ hz =>
    ⟨⟨hz.1,((he hz.1).mp hz.2).1.resolve_left h1⟩,
      ⟨hz.1,((he hz.1).mp hz.2).2.resolve_left h2⟩⟩)
    (fun _ hz => ⟨hz.1.1,(he hz.1.1).mpr ⟨.inr hz.1.2,.inr hz.2.2⟩⟩)

theorem finite_profiles (hd : finrank ℝ E ≤ 3) (hp : p ≠ 0) (S : Set E) :
    (profiles S p).Finite := by
  by_cases h : ∃ f g, Contact S p f ∧ Contact S p g ∧
      ¬ zeros S f ⊆ zeros S g ∧ ¬ zeros S g ⊆ zeros S f
  · obtain ⟨f,g,hf,hg,hn,hm⟩ := h
    exact Finset.finite_toSet _ |>.subset (four_profiles hd hp hf hg hn hm)
  let rank := fun (Z : Set E) => finrank ℝ (Submodule.span ℝ Z)
  apply Set.Finite.of_finite_image (f := rank)
  · refine (Finset.range 4).finite_toSet.subset ?_
    rintro _ ⟨Z,_,rfl⟩
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le
      ((Submodule.span ℝ Z).finrank_le.trans hd))
  rintro _ ⟨f,hf,rfl⟩ _ ⟨g,hg,rfl⟩ he
  by_cases hn : zeros S f ⊆ zeros S g
  · exact zeros_rigid hn he
  exact (zeros_rigid (show zeros S g ⊆ zeros S f by
    by_contra hm
    exact h ⟨f,g,hf,hg,hn,hm⟩) he.symm).symm

end ChainOptima.Positive
