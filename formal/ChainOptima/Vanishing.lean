import ChainOptima.ParetoActive

/-! Elementary estimates for real functions whose absolute values
have finite positive superlevel sets. -/

noncomputable section
namespace ChainOptima

open scoped Classical

variable {α : Type*} {f g : α → ℝ}

theorem FiniteUpper.mono (hf : FiniteUpper f) (h : ∀ x, g x ≤ f x) : FiniteUpper g := by
  intro b hb
  exact (hf b hb).subset (fun x hx => le_trans hx (h x))

theorem finite_upper_zero : FiniteUpper (fun _ : α => (0:ℝ)) := by
  intro b hb
  simp [not_le.mpr hb]

theorem FiniteUpper.scale (hf : FiniteUpper f) {c : ℝ} (hc : 0 ≤ c) :
    FiniteUpper (fun x => c * f x) := by
  rcases hc.eq_or_lt with h|h
  · subst c
    simpa only [zero_mul] using (finite_upper_zero (α := α))
  intro b hb
  refine (hf _ (div_pos hb h)).subset ?_
  intro x hx
  exact (div_le_iff₀ h).mpr (by rw [mul_comm]; exact hx)

def Vanishes (f : α → ℝ) := FiniteUpper (fun x => |f x|)

theorem Vanishes.scale (hf : Vanishes f) (c : ℝ) : Vanishes (fun x => c * f x) := by
  simp only [Vanishes,abs_mul]
  exact FiniteUpper.scale hf (abs_nonneg c)

theorem Vanishes.sub (hf : Vanishes f) (hg : Vanishes g) :
    Vanishes (fun x => f x - g x) := by
  exact (FiniteUpper.add hf hg).mono fun x => abs_sub _ _

theorem Vanishes.bound (hf : Vanishes f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |f x| ≤ C := by
  let H := hf 1 one_pos
  let C := ∑ x ∈ H.toFinset, |f x|
  have hc : 0 ≤ C := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨1+C,add_nonneg zero_le_one hc,?_⟩
  intro x
  rcases le_total 1 |f x| with hx|hx
  · have h : |f x| ≤ C := Finset.single_le_sum (f := fun y => |f y|)
      (fun _ _ => abs_nonneg _) (H.mem_toFinset.mpr hx)
    exact h.trans (le_add_of_nonneg_left zero_le_one)
  exact hx.trans (le_add_of_nonneg_right hc)

theorem FiniteUpper.max_on (hf : FiniteUpper f) {A : Set α} {x : α} (hx : x ∈ A)
    (hp : 0 < f x) : ∃ y ∈ A, 0 < f y ∧ ∀ z ∈ A, f z ≤ f y := by
  let H := hf _ hp
  let E := H.toFinset.filter (· ∈ A)
  have he : x ∈ E := Finset.mem_filter.mpr ⟨H.mem_toFinset.mpr (le_refl (f x)),hx⟩
  obtain ⟨y,hy,h⟩ := E.exists_max_image f ⟨x,he⟩
  refine ⟨y,(Finset.mem_filter.mp hy).2,hp.trans_le (h x he),?_⟩
  intro z hz
  rcases le_total (f x) (f z) with h'|h'
  · exact h _ (Finset.mem_filter.mpr ⟨H.mem_toFinset.mpr h',hz⟩)
  exact h'.trans (h x he)

end ChainOptima
