import CutOverlaps.HistoryNormalPlane

/-! Use powers of the linearized word as actual blocked letters.
In the plane at least one of two consecutive powers still rotates. -/

noncomputable section
open Set Filter Topology RealMultipliers MobiusOverlaps.Cuts
open scoped Classical Pointwise
namespace CutOverlaps.History.Sets
open DistinctPressure.Pressure
variable {A : Type*} {f : A → ℂ → ℂ} {Ω K : Set ℂ} {o x y : ℂ} {n m : ℕ}
    {a b : Function.End Ω}


variable [Fintype A] [Nonempty A] {F : OpenFamily Ω f} {s t : ℝ}

open TestGeometry (product)
variable {D : ℝ} {I U V : Set ℂ} {q : ℂ}


structure LinearLetter (Ω : Set ℂ) (f : A → ℂ → ℂ) (D : ℝ) (i : A) (q : ℂ) : Prop where
  pos : 0 < ‖q‖
  small : ‖q‖ < 1
  real : D = 1 → q.im = 0
  nonreal : D = 2 → q.im ≠ 0
  rule : ∀ z ∈ Ω, f i z = q * z

omit [Fintype A] [Nonempty A] in
theorem invariant_word {T : Set ℂ} (letters : ∀ i, MapsTo (f i) T T) (w : List A) :
    MapsTo (RealMultipliers.word f w) T T := by
  induction w with
  | nil => exact mapsTo_id _
  | cons i w ih => exact (letters i).comp ih

omit [Fintype A] in
theorem AxisDomain.block (axis : AxisDomain Ω K f) (n : ℕ) :
    AxisDomain Ω K (product f : Word A n → ℂ → ℂ) := by
  obtain ⟨E,op,sub,inside,closed,stable⟩ := axis
  refine ⟨E,op,sub,inside,closed,?_⟩
  intro u
  rw [product_word]
  exact invariant_word stable _

theorem Centered.long (C : Centered F K D) (N : ℕ) :
    ∃ n ≥ N, ∃ u : Word A n, ∃ q : ℂ, LinearLetter Ω (product f) D u q := by
  obtain ⟨w,ne,q,positive,small,real,nonreal,rule⟩ := C.scale
  obtain ⟨r,large,rot⟩ : ∃ r ≥ N + 1, D = 2 → (q^r).im ≠ 0 := by
    by_cases d : D = 2
    · rcases nonreal_consecutive (nonreal d) (N+1) with h|h
      · exact ⟨_,le_rfl,fun _ => h⟩
      exact ⟨_,Nat.le_succ _,fun _ => h⟩
    exact ⟨_,le_rfl,fun h => False.elim (d h)⟩
  obtain ⟨v,len,eq⟩ := iterate_word f w r
  obtain ⟨u,same⟩ := one_block f len
  have high : N ≤ w.length * r := (Nat.le_succ N).trans
    (large.trans (Nat.le_mul_of_pos_left _ (List.length_pos_iff.mpr ne)))
  refine ⟨_,high,u,q^r,?_,?_,?_,rot,?_⟩
  · rw [norm_pow]; exact pow_pos positive _
  · rw [norm_pow]; exact pow_lt_one₀ positive.le small (by omega)
  · intro d
    rw [←ofReal_re_of_im (real d),←Complex.ofReal_pow,Complex.ofReal_im]
  intro z hz
  rw [same,eq]
  suffices ∀ m : ℕ, (RealMultipliers.word f w)^[m] z = q^m*z from this r
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply',rule _ ((F.maps w).iterate m hz),ih,pow_succ',mul_assoc]


end CutOverlaps.History.Sets
