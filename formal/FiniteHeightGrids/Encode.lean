import FiniteHeightGrids.Pool

/-!
Each row carries a bit and a slot number for each column. Switching
the bit off uses the free zero. The slot number in an inactive column
is immaterial, and several rows may have equal heights.
-/

noncomputable section
namespace FiniteHeightGrids
open scoped Classical

variable {R I : Type*} {μ : R → ℝ} {h : R → I → ℝ}
variable {A : I → Finset ℝ} {m : I → ℕ} {p q : ℝ} {w : I → ℝ}

abbrev Pattern (m : I → ℕ) := ∀ i, Bool × Fin (m i)

abbrev Slot (m : I → ℕ) := Σ i, Fin (m i)

def locate (m : I → ℕ) (r : Pattern m) (i : I) : Slot m := ⟨i,(r i).2⟩

def display (v : Slot m → ℝ) (r : Pattern m) (i : I) :=
  if (r i).1 then v (locate m r i) else 0

theorem encode (ha : Valid μ h A) (hm : ∀ i, 0 < m i)
    (hA : ∀ i, (A i).card ≤ m i) :
    ∃ (tag : R → Pattern m) (v : Slot m → ℝ),
      (∀ j, 0 ≤ v j) ∧ ∀ r, display v (tag r) = h r := by
  have he (i : I) : Nonempty (↥(A i) ↪ Fin (m i)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hA i)
  let e (i : I) := Classical.choice (he i)
  let v (j : Slot m) := max 0 (Function.extend (e j.1) Subtype.val (fun _ => 0) j.2)
  let tag (r : R) (i : I) : Bool × Fin (m i) :=
    if hi : h r i ∈ A i then (true,e i ⟨h r i,hi⟩) else (false,⟨0,hm i⟩)
  refine ⟨tag,v,fun _ => le_max_left _ _,?_⟩
  intro r
  ext i
  by_cases hi : h r i ∈ A i
  · simp only [display,locate,tag,dif_pos hi,if_true,v]
    rw [(e i).injective.extend_apply,max_eq_right (ha.nonneg r i)]
  · simp only [display,tag,dif_neg hi,Bool.false_eq_true,if_false]
    exact ((ha.fits r i).resolve_right hi).symm

theorem display_factors (ν : Pattern m → ℝ) (v : Slot m → ℝ) :
    effective ν (display v) ∈ logFactors (locate m) := by
  refine ⟨fun r => Real.log (ν r),fun j => Real.log (v j),?_⟩
  intro r i h₀
  simp only [effective,display] at h₀ ⊢
  split at h₀
  · rename_i hi
    rw [if_pos hi]
    exact Real.log_mul (left_ne_zero_of_mul h₀.ne') (right_ne_zero_of_mul h₀.ne')
  · simp at h₀

variable [Fintype R] [Fintype I] [DecidableEq I]

theorem compress (hp : 1 < p) (hq : 1 < q) (hw : ∀ i, 0 < w i)
    (ha : Valid μ h A) (hm : ∀ i, 0 < m i) (hA : ∀ i, (A i).card ≤ m i)
    (hc : bounded q 1 (effective μ h)) :
    ∃ a ∈ body q (locate m), objective p w a = objective p w (effective μ h) := by
  obtain ⟨tag,v,hv,he⟩ := encode ha hm hA
  have hμ (r : R) := (ha.mass r).le
  have hg (u : Pattern m) (i : I) : 0 ≤ display v u i := by
    unfold display
    split
    · exact hv _
    · exact le_rfl
  have h₀ : bounded q 1 (effective (pooled μ tag) (display v)) := by
    intro s
    rw [pooled_assign μ (display v) tag he s]
    exact hc _
  have h₁ (u : Pattern m) (i : I) :
      0 ≤ effective (pooled μ tag) (display v) u i :=
    mul_nonneg (pooled_nonneg hμ tag u) (hg u i)
  exact ⟨_,⟨⟨unit_box hq h₁ h₀,display_factors _ _⟩,h₀⟩,
    pooled_objective hp hw hμ hg tag he⟩

end FiniteHeightGrids
