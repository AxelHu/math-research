import ConditionalPowers.OriginalReturnLemma
import ConditionalPowers.OriginalReturnWeights

/-! One auxiliary alphabet works simultaneously for every depth, every
sample size and every empirical list. A sample label specifies a small
cylinder containing only points near its target, with no separation
assumption on the target points. -/

noncomputable section
open Set Real
namespace ConditionalPowers.OriginalReturnClass
open OriginalSourceFamilies OriginalReturnWeights ResonantClocks.Resonance

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (S : Base F)

structure Ready {n : ℕ} (C : ℝ) (aux : Fin (n+1) → Block S) : Prop where
  positive : 0 < C
  enough : Sufficient S (range aux)
  upper : ∀ a, (aux a).time ≤ C
  near : ∀ t : ℝ, 0 < t → ∀ x ∈ carrier S, ∃ v : Block S,
    readBlock (rotation S) v ∈ component S ∧ t ≤ v.time ∧ v.time ≤ t+C ∧
    ∀ y ∈ carrier S, dist (applyWord S v.letters y) x ≤ C * exp (-t)

theorem ready [Nonempty S.J] (hc : ∀ i j, Comm S.d i j) :
    ∃ C : ℝ, ∃ n : ℕ, ∃ aux : Fin (n+1) → Block S, Ready S C aux := by
  obtain ⟨C,hC,n,w,h₁,h₂,h₃⟩ := return_lemma S hc
  exact ⟨C,n,w,hC,h₁,h₂,h₃⟩

theorem Ready.weaken {S : Base F} {C D : ℝ} {n : ℕ} {aux : Fin (n+1) → Block S}
    (h : Ready S C aux) (he : C ≤ D) : Ready S D aux := by
  refine ⟨h.positive.trans_le he,h.enough,fun i => (h.upper i).trans he,?_⟩
  intro t ht x hx
  obtain ⟨v,hv,hl,hu,hy⟩ := h.near t ht x hx
  exact ⟨v,hv,hl,hu.trans (add_le_add_right he _),fun y h' =>
    (hy y h').trans (mul_le_mul_of_nonneg_right he (exp_pos _).le)⟩

structure Dictionary {n m : ℕ} (C t : ℝ) (aux : Fin (n+1) → Block S)
    (x : Fin m → Space S) (w : Fin (n+m+1) → Block S) : Prop where
  enough : Sufficient S (range w)
  time : ∀ a, (w a).time ≤ t+C
  fixed : ∀ a, w (tags n m (.inl a)) = aux a
  lower : ∀ b, t ≤ (w (tags n m (.inr b))).time
  image : ∀ b y, y ∈ carrier S →
    dist (applyWord S (w (tags n m (.inr b))).letters y) (x b) ≤ C * exp (-t)

theorem dictionary {n m : ℕ} {C t : ℝ} {aux : Fin (n+1) → Block S}
    (h : Ready S C aux) (ht : 0 < t) {x : Fin m → Space S}
    (hx : ∀ b, x b ∈ carrier S) :
    ∃ w : Fin (n+m+1) → Block S, Dictionary S C t aux x w := by
  choose v hv hl hu hn using fun b => h.near t ht _ (hx b)
  let w : Fin (n+m+1) → Block S := Sum.elim aux v ∘ (tags n m).symm
  have left (a) : w (tags n m (.inl a)) = aux a := by simp [w]
  have right (b) : w (tags n m (.inr b)) = v b := by simp [w]
  have sub : range aux ⊆ range w := by
    rintro _ ⟨a,rfl⟩
    exact ⟨_,left a⟩
  have ok (a) : w a ∈ neutral S (componentLabel S) := by
    obtain ⟨b|b,rfl⟩ := (tags n m).surjective a
    · rw [left]
      exact h.enough.1 (mem_range_self _)
    · rw [right]
      exact (neutral_iff S _).mpr (hv b)
  refine ⟨w,sufficient_mono S h.enough sub (range_subset_iff.mpr ok),?_,left,?_,?_⟩
  · intro a
    obtain ⟨b|b,rfl⟩ := (tags n m).surjective a
    · rw [left]
      exact (h.upper b).trans (le_add_of_nonneg_left ht.le)
    · rw [right]
      exact hu b
  · intro b; rw [right]; exact hl b
  · intro b; rw [right]; exact hn b

end ConditionalPowers.OriginalReturnClass
