import PrimeObstruction.SymDepth

/-! # A compatible choice of target projections -/

noncomputable section
namespace PrimeObstruction.Symmetric

open Sum Finset

variable {X Y : Type*} {b : X} {p q : X ⊕ Y → Y}

def marked (b : X) (p : X ⊕ Y → Y) : Set Y := {y | p (inl b) = p (inr y)}

/-- The choice depends only on the marked block in the right alphabet. -/
def chooseAssignment (e : X ≃ Y) (b : X) (s : Set Y) : X ≃ Y := by
  letI : Nonempty (X ≃ Y) := ⟨e⟩
  exact Classical.epsilon (fun τ : X ≃ Y => τ b ∈ s)

def target (e : X ≃ Y) (b : X) (w : FreeGroup (X ⊕ Y)) (p : X ⊕ Y → Y) :=
  reset (chooseAssignment e b (marked b p)) w

lemma target_exists (e : X ≃ Y) (b : X) (hp : Good p) :
    ∃ g : Fix b, ∀ w, FreeGroup.map p (act g w) = FreeGroup.map p (target e b w p) := by
  apply match_reset b hp
  obtain ⟨τ, hτ⟩ := hp
  letI : Nonempty (X ≃ Y) := ⟨e⟩
  exact Classical.epsilon_spec (show ∃ a : X ≃ Y, a b ∈ marked b p from ⟨τ, hτ b⟩)

lemma target_equiv (e : X ≃ Y) (b : X) (w : FreeGroup (X ⊕ Y))
    (h : Refines p q) (h' : Refines q p) : target e b w p = target e b w q := by
  have he : marked b p = marked b q :=
    Set.ext fun _ => ⟨h _ _, h' _ _⟩
  rw [target, target, he]

lemma Good.turn {p : X ⊕ Y → Y} (hp : Good p) (g : Fix b) : Good (p ∘ turn g) := by
  obtain ⟨σ, hσ⟩ := hp
  exact ⟨g.val.symm.trans σ, fun x => hσ (g.val.symm x)⟩

lemma target_turn (e : X ≃ Y) (w : FreeGroup (X ⊕ Y)) (p : X ⊕ Y → Y) (g : Fix b) :
    target e b w (p ∘ turn g) = target e b w p := by
  have he : marked b (p ∘ turn g) = marked b p := by
    have h : g.val.symm b = b := g.val.symm_apply_eq.mpr (fix_apply g).symm
    simp [marked, turn, h]
  rw [target, target, he]

variable [Fintype X] [Fintype Y] [DecidableEq Y]

lemma rank_turn (p : X ⊕ Y → Y) (g : Fix b) : rank (p ∘ turn g) = rank p := by
  classical
  have he : univ.image (turn (Y := Y) g) = univ := by
    ext i
    simp only [mem_image, mem_univ, true_and, iff_true]
    cases i with
    | inl x => exact ⟨inl (g.val x), by simp [turn]⟩
    | inr y => exact ⟨inr y, rfl⟩
  rw [rank, rank, ← image_image, he]

lemma reach_next {r : ℕ} {w v : FreeGroup (X ⊕ Y)} (e : X ≃ Y)
    (hl : Invariant b (lower X Y r) w) (ht : v ∈ lower X Y r)
    (h : ∀ p ∈ level X Y r, FreeGroup.map p (w*v) = FreeGroup.map p (target e b w p)) :
    Invariant b (lower X Y (r+1)) (w*v) := by
  rw [lower_iff]
  intro p hp hr
  apply invariant_kernel.mpr
  intro g
  have hg := hp.turn g
  have he := rank_turn p g
  rw [act, FreeGroup.map.comp]
  rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hr | hr
  · have hv (q : X ⊕ Y → Y) (hq : Good q) (hs : rank q < r) : FreeGroup.map q v = 1 :=
      MonoidHom.mem_ker.mp (show v ∈ kernel q from
        (show lower X Y r ≤ kernel q from iInf_le_of_le q (iInf_le _ ⟨hq, hs⟩)) ht)
    rw [map_mul, map_mul, hv p hp hr, hv _ hg (he.trans_lt hr), ← FreeGroup.map.comp]
    exact congrArg (· * 1) ((invariant_kernel.mp (lower_iff.mp hl p hp hr)) g)
  · rw [h p (mem_level.mpr ⟨hp, hr⟩), h _ (mem_level.mpr ⟨hg, he.trans hr⟩),
      target_turn, ← FreeGroup.map.comp]
    exact congrArg (FreeGroup.map p) (act_reset g _ _)

end PrimeObstruction.Symmetric
