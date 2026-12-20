import FiniteHeightGrids.Ratio

/-! A single finite alphabet of heights for all columns. -/

noncomputable section
namespace FiniteHeightGrids
open scoped Classical

variable {R I : Type} {μ : R → ℝ} {h : R → I → ℝ} {B : Finset ℝ}
variable {k : ℕ} {p q : ℝ} {w : I → ℝ}

def common (k : ℕ) (A : I → Finset ℝ) :=
  ∃ B : Finset ℝ, B.card ≤ k ∧ A = fun _ => B

abbrev SharedPattern (I : Type) (k : ℕ) := I → Bool × Fin k

def sharedSlot (I : Type) (k : ℕ) (r : SharedPattern I k) (i : I) := (r i).2

def sharedDisplay (v : Fin k → ℝ) (r : SharedPattern I k) (i : I) :=
  if (r i).1 then v (sharedSlot I k r i) else 0

theorem shared_encode (ha : Valid μ h (fun _ => B)) (hk : 0 < k) (hB : B.card ≤ k) :
    ∃ (tag : R → SharedPattern I k) (v : Fin k → ℝ),
      (∀ j, 0 ≤ v j) ∧ ∀ r, sharedDisplay v (tag r) = h r := by
  obtain ⟨e⟩ : Nonempty (↥B ↪ Fin k) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hB)
  let v (j : Fin k) := max 0 (Function.extend e Subtype.val (fun _ => 0) j)
  let tag (r : R) (i : I) : Bool × Fin k :=
    if hi : h r i ∈ B then (true,e ⟨h r i,hi⟩) else (false,⟨0,hk⟩)
  refine ⟨tag,v,fun _ => le_max_left _ _,?_⟩
  intro r
  ext i
  by_cases hi : h r i ∈ B
  · simp only [sharedDisplay,sharedSlot,tag,dif_pos hi,if_true,v]
    rw [e.injective.extend_apply,max_eq_right (ha.nonneg r i)]
  · simp only [sharedDisplay,tag,dif_neg hi,Bool.false_eq_true,if_false]
    exact ((ha.fits r i).resolve_right hi).symm

theorem shared_factors (ν : SharedPattern I k → ℝ) (v : Fin k → ℝ) :
    effective ν (sharedDisplay v) ∈ logFactors (sharedSlot I k) := by
  refine ⟨fun r => Real.log (ν r),fun j => Real.log (v j),?_⟩
  intro r i h₀
  simp only [effective,sharedDisplay] at h₀ ⊢
  split at h₀
  · rename_i hi
    rw [if_pos hi]
    exact Real.log_mul (left_ne_zero_of_mul h₀.ne') (right_ne_zero_of_mul h₀.ne')
  · simp at h₀

variable [Fintype I] [DecidableEq I]

theorem shared_compress (hp : 1 < p) (hq : 1 < q) (hw : ∀ i, 0 < w i)
    (hk : 0 < k) {x : ℝ} (hx : x ∈ limited p q w (common k)) :
    ∃ a ∈ body q (sharedSlot I k), objective p w a = x := by
  obtain ⟨R,fR,_,μ,h,A,ha,⟨B,hB,rfl⟩,hc,rfl⟩ := hx
  obtain ⟨tag,v,hv,he⟩ := shared_encode ha hk hB
  have hμ (r : R) := (ha.mass r).le
  have hg (u : SharedPattern I k) (i : I) : 0 ≤ sharedDisplay v u i := by
    unfold sharedDisplay
    split
    · exact hv _
    · exact le_rfl
  have h₀ : bounded q 1 (effective (pooled μ tag) (sharedDisplay v)) := by
    intro s
    rw [pooled_assign μ (sharedDisplay v) tag he s]
    exact hc _
  have h₁ (u : SharedPattern I k) (i : I) :
      0 ≤ effective (pooled μ tag) (sharedDisplay v) u i :=
    mul_nonneg (pooled_nonneg hμ tag u) (hg u i)
  exact ⟨_,⟨⟨unit_box hq h₁ h₀,shared_factors _ _⟩,h₀⟩,
    pooled_objective hp hw hμ hg tag he⟩

theorem shared_recover [Nonempty I] (hp : 1 < p) {a : SharedPattern I k → I → ℝ}
    (ha : a ∈ body q (sharedSlot I k)) (ho : 0 < objective p w a) :
    objective p w a ∈ limited p q w (common k) := by
  have hn : ∀ r i, 0 ≤ a r i := ha.1.1.1
  obtain ⟨μ,v,hμ,hv,hf⟩ := factors_positive ha.1.2
  let B := Finset.univ.image v
  let ν (r : Subtype (live a)) := μ r.val
  let g (r : Subtype (live a)) (i : I) :=
    if 0 < a r.val i then v (sharedSlot I k r.val i) else 0
  have he : effective ν g = trim a := by
    ext r i
    simp only [effective,ν,g,trim]
    split
    · rename_i hi
      exact (hf _ _ hi).symm
    · rename_i hi
      rw [mul_zero]
      exact le_antisymm (hn _ _) (le_of_not_gt hi)
  have hg : Valid ν g (fun _ => B) := by
    refine ⟨fun r => hμ r.val,?_,?_,?_⟩
    · intro r i
      unfold g
      split
      · exact (hv _).le
      · exact le_rfl
    · intro r
      obtain ⟨i,hi⟩ := r.property
      exact ⟨i,by unfold g; rw [if_pos hi]; exact hv _⟩
    · intro r i
      unfold g
      split
      · exact Or.inr (Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩)
      · exact Or.inl rfl
  have hB : B.card ≤ k := Finset.card_image_le.trans
    (by rw [Finset.card_univ,Fintype.card_fin])
  refine ⟨Subtype (live a),inferInstance,trim_nonempty hp hn ho,ν,g,fun _ => B,hg,
    ⟨B,hB,rfl⟩,?_⟩
  rw [he]
  exact ⟨trim_bound hn ha.2,trim_objective hp hn w⟩

end FiniteHeightGrids
