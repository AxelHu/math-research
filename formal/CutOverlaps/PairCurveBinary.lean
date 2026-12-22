import CutOverlaps.PairCurvePadding

/-! Auxiliary binary words are first constructed in the padded
alphabet and then expanded, with exact original lengths. -/

noncomputable section
open Set Metric Filter Topology Function HolomorphicOverlaps AnalyticOverlaps.Field
namespace CutOverlaps.Curve.Padding

variable {A : Type*} {U : Set ℂ} {f : A → ℂ → ℂ} (t : Padding U f)

include t in
theorem binary {R S : ℝ} (outer : U ⊆ closedBall 0 R)
    (hs : 0 < S) (inside : closedBall 0 S ⊆ U) :
    ∃ (r σ d D : ℝ) (v : Bool → List A) (ℓ : ℕ),
      0 < r ∧ 64 * r ≤ S ∧
      Blocks (word f ∘ v) (ball 0 (2*r)) σ (1/2) D ∧
      Separated (word f ∘ v) (closedBall 0 r) σ d ∧
      ∀ b, (v b).length = ℓ := by
  obtain ⟨j,hj⟩ := t.separate
  obtain ⟨r,d,hr,hrs,hd,sep⟩ :=
    separated_disk t.padded t.zero (show 0 < S / 64 by positivity) hj
  have disk : closedBall (0:ℂ) (2*r) ⊆ U :=
    (closedBall_subset_closedBall (by linarith)).trans inside
  have lower (i : A) : LowerOn U (t.letter i) (t.κ ^ (t.n+1)) := by
    simpa only [t.pad_length,List.length_cons,List.length_nil,letter] using t.bound (t.pad [i])
  obtain ⟨k,D,blocks,separate⟩ := construct_blocks t.op outer t.padded (pow_pos t.pos _)
    lower (fun _ hz => t.scale hz) t.shrink.1 t.shrink.2 hr disk hd sep
  let v := twoWords t.ref j k
  have same : word f ∘ (t.spread ∘ v) = word t.letter ∘ v := by
    funext b
    exact t.spread_word _
  refine ⟨r,(t.κ ^ (t.n+1))^(k+1),|t.a^(t.n+1)|^k*d,D,t.spread ∘ v,(t.n+1)*(k+1),hr,by linarith,?_,?_,?_⟩
  · rw [same]; exact blocks
  · rw [same]; exact separate
  intro b
  rw [comp_apply,spread_length]
  exact congrArg ((t.n+1)*·) (twoWords_length k b)

end CutOverlaps.Curve.Padding