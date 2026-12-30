import PrimeObstruction.SymCorrection

/-! # Exact independence of the assignments at every marked partition -/

noncomputable section
namespace PrimeObstruction.Symmetric

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

lemma ascend (e : X ≃ Y) (b : X) (r : ℕ) :
    ∃ w : FreeGroup (X ⊕ Y), Weight b w ∧ Invariant b (lower X Y r) w := by
  classical
  letI : Fintype (Fix b) := Fintype.ofFinite _
  induction r with
  | zero =>
    obtain ⟨w, hw⟩ := initial (Y := Y) b
    exact ⟨w, hw, lower_iff.mpr (fun _ _ h => (Nat.not_lt_zero _ h).elim)⟩
  | succ r ih =>
    obtain ⟨w, hw, hi⟩ := ih
    let n := Fintype.card (X ⊕ Y → Y)
    have hn : n ≤ 2 ^ (n+1) := Nat.le_of_succ_le Nat.lt_two_pow_self.le
    obtain ⟨v, hv, hl, hh⟩ := deepen hw hi (n+1)
    obtain ⟨u, hu, hu', hc, _⟩ :=
      corrections e (Nat.succ_pos _) hn hh _ (Finset.Subset.refl _)
    exact ⟨v*u, hv.correct hu, reach_next e hl hu' hc⟩

def Uniform (b : X) (w : FreeGroup (X ⊕ Y)) : Prop :=
  ∀ (σ τ : X ≃ Y) (β : Y → Y), β (σ b) = β (τ b) →
    FreeGroup.map (β ∘ player σ) w = FreeGroup.map (β ∘ player τ) w

theorem uniform_word (e : X ≃ Y) (b : X) :
    ∃ w : FreeGroup (X ⊕ Y), Weight b w ∧ Uniform b w := by
  obtain ⟨w, hw, hi⟩ := ascend e b (Fintype.card Y + 1)
  refine ⟨w, hw, ?_⟩
  intro σ τ β ht
  let p := β ∘ player σ
  have hp : Good p := (good_player σ).map β
  have hr : rank p < Fintype.card Y + 1 := Nat.lt_succ_of_le (Finset.card_le_univ _)
  obtain ⟨g, hg⟩ := match_reset b hp τ ht
  have he := (invariant_kernel.mp (lower_iff.mp hi p hp hr)) g
  rw [hg, reset, FreeGroup.map.comp] at he
  exact he.symm

end PrimeObstruction.Symmetric
