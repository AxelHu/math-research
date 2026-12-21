import SliceWindows.LogCutoff

/-!
# Deterministic passage from short windows to long ones

A path records the successive one-step informations.  We keep errors in
information units until the last normalization.  Splitting whenever the
length exceeds twice the cutoff leaves only lengths between b and 2b, with
no loss and no residual interval.
-/

open Finset Filter

noncomputable section

namespace SliceWindows

def segment (u : ℕ → ℝ) (i l : ℕ) : ℝ :=
  ∑ r ∈ range l, u (i+r)

def starts (n l : ℕ) : Finset ℕ := range (n+1-l)

theorem mem_starts {i n l : ℕ} : i ∈ starts n l ↔ i+l ≤ n := by
  rw [starts, mem_range]
  omega

theorem starts_subset {n l : ℕ} (hl : 1 ≤ l) : starts n l ⊆ range n := by
  intro i hi
  have := mem_starts.mp hi
  exact mem_range.mpr (by omega)

lemma segment_add (u : ℕ → ℝ) (i a b : ℕ) :
    segment u i (a+b) = segment u i a + segment u (i+a) b := by
  simp only [segment, sum_range_add, Nat.add_assoc]

lemma segment_nonneg {u : ℕ → ℝ} (hu : ∀ j, 0 ≤ u j) (i l : ℕ) :
    0 ≤ segment u i l :=
  sum_nonneg fun _ _ => hu _

lemma segment_mono {u : ℕ → ℝ} (hu : ∀ j, 0 ≤ u j)
    {i l m : ℕ} (h : l ≤ m) : segment u i l ≤ segment u i m :=
  sum_le_sum_of_subset_of_nonneg (range_mono h) fun _ _ _ => hu _

theorem shifted_sum_le {n l d m : ℕ} {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i)
    (h : d+m ≤ l) :
    ∑ i ∈ starts n l, f (i+d) ≤ ∑ i ∈ starts n m, f i := by
  have hi : Set.InjOn (fun i : ℕ => i+d) ↑(starts n l) :=
    fun _ _ _ _ hij => Nat.add_right_cancel hij
  have hs : (starts n l).image (fun i => i+d) ⊆ starts n m := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    have := mem_starts.mp hi
    exact mem_starts.mpr (by omega)
  rw [← sum_image hi]
  exact sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => hf _

def absCost (u : ℕ → ℝ) (t : ℝ) (n l : ℕ) : ℝ :=
  ∑ i ∈ starts n l, |segment u i l - t*l|

def upperCost (u : ℕ → ℝ) (t : ℝ) (n l : ℕ) : ℝ :=
  ∑ i ∈ starts n l, max (segment u i l - t*l) 0

theorem absCost_add (u : ℕ → ℝ) (t : ℝ) (n a b : ℕ) :
    absCost u t n (a+b) ≤ absCost u t n a + absCost u t n b := by
  unfold absCost
  calc
    _ ≤ ∑ i ∈ starts n (a+b),
          (|segment u i a - t*a| + |segment u (i+a) b - t*b|) := by
      apply sum_le_sum
      intro i _
      rw [segment_add, Nat.cast_add, show
        segment u i a + segment u (i+a) b - t*(a+b : ℝ) =
        (segment u i a - t*a) + (segment u (i+a) b - t*b) by ring]
      exact abs_add_le _ _
    _ ≤ _ := by
      rw [sum_add_distrib]
      exact add_le_add
        (shifted_sum_le (n := n) (d := 0) (f := fun i => |segment u i a - t*a|)
          (fun _ => abs_nonneg _) (by omega))
        (shifted_sum_le (n := n) (d := a) (f := fun i => |segment u i b - t*b|)
          (fun _ => abs_nonneg _) le_rfl)

/-- Uniform control on one multiplicative band gives the same constant
for every longer window of the very same path. -/
theorem band_to_all {u : ℕ → ℝ} {t δ : ℝ} {b n : ℕ} (hb : 1 ≤ b)
    (h : ∀ l, b ≤ l → l ≤ 2*b → absCost u t n l ≤ δ*n*l) :
    ∀ l, b ≤ l → absCost u t n l ≤ δ*n*l := by
  intro l
  induction l using Nat.strong_induction_on with
  | h l ih =>
    intro hl
    by_cases hshort : l ≤ 2*b
    · exact h l hl hshort
    have h₁ := h b le_rfl (by omega)
    have h₂ := ih (l-b) (by omega) (by omega)
    have hr := (absCost_add u t n b (l-b)).trans (add_le_add h₁ h₂)
    rw [← mul_add, ← Nat.cast_add, Nat.add_sub_of_le hl] at hr
    exact hr

/-- The iterated short-window conclusion of the scenery argument. -/
def Spatial (u : ℕ → ℝ) (t : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ b : ℕ in atTop, ∀ᶠ n : ℕ in atTop, absCost u t n b ≤ δ*n*b

theorem Spatial.long {u : ℕ → ℝ} {t : ℝ} (h : Spatial u t) {δ : ℝ} (hd : 0 < δ) :
    ∃ b : ℕ, 1 ≤ b ∧ ∀ᶠ n : ℕ in atTop, ∀ l ≥ b, absCost u t n l ≤ δ*n*l := by
  obtain ⟨b,hb⟩ := eventually_atTop.1 ((h δ hd).and (eventually_ge_atTop 1))
  have hb1 := (hb b le_rfl).2
  refine ⟨b,hb1,?_⟩
  have hall : ∀ᶠ n : ℕ in atTop, ∀ l ∈ Icc b (2*b), absCost u t n l ≤ δ*n*l :=
    (Finset.eventually_all _).2 fun l hl => (hb l (mem_Icc.mp hl).1).1
  filter_upwards [hall] with n hn
  exact band_to_all hb1 fun l hl hu => hn l (mem_Icc.mpr ⟨hl,hu⟩)

end SliceWindows
