import ExposureLength.Exposure

/-! A chain of n strict exposed faces is encoded by n forms.
Their simultaneous nonpositive set in the initial cone is precisely
the final face, where all the forms vanish. -/

noncomputable section
namespace TangentChains.Length

open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G B K : Set E} {p : E} {n : ℕ}

theorem Steps.encode (hs : Steps G B n) :
    ∃ F : Fin n → E →ₗ[ℝ] ℝ, (∀ x ∈ B, ∀ i, F i x = 0) ∧
      ∀ x ∈ G, (∀ i, F i x ≤ 0) → x ∈ B := by
  induction hs with
  | stop G =>
    exact ⟨Fin.elim0,fun _ _ i => Fin.elim0 i,fun _ hx _ => hx⟩
  | @next A D C n hex htail ih =>
    obtain ⟨g,hg,rfl,_⟩ := hex
    obtain ⟨F,h0,hF⟩ := ih
    refine ⟨Fin.cons g F,?_,?_⟩
    · intro x hx i
      cases i using Fin.cases with
      | zero => exact (htail.subset hx).2
      | succ j => exact h0 x hx j
    intro x hx hi
    have he : g x = 0 := le_antisymm (hi 0) (hg x hx)
    exact hF x ⟨hx,he⟩ fun j => hi j.succ

theorem Steps.positive (hs : Steps (tangent K p) B n)
    (hd : ¬B ⊆ closure (radial K p ∩ B)) : 0 < n := by
  cases hs with
  | stop =>
    have he : radial K p ∩ tangent K p = radial K p :=
      Set.inter_eq_self_of_subset_left subset_closure
    rw [he] at hd
    exact (hd (Set.Subset.refl _)).elim
  | next => exact Nat.succ_pos _

theorem exists_nonnegative {ι : Type*} [Nonempty ι] {F : ι → E →ₗ[ℝ] ℝ}
    (h0 : ∀ x ∈ B, ∀ i, F i x = 0) (hF : ∀ x ∈ G, (∀ i, F i x ≤ 0) → x ∈ B)
    {x : E} (hx : x ∈ G) : ∃ i, 0 ≤ F i x := by
  by_contra! hn
  have hb := hF x hx fun i => (hn i).le
  obtain ⟨i⟩ := (inferInstance : Nonempty ι)
  exact (hn i).ne (h0 x hb i)

end TangentChains.Length
