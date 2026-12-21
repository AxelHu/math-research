import CayleyGame.Sweep
import CayleyGame.Correct

/-! # Simultaneous correction and descent over the set of players -/

noncomputable section

namespace CayleyGame

/-- Number of derived steps with k players outside the active set. -/
def depth (k : ℕ) := Nat.clog 2 (max 2 k)

lemma depth_pos (k : ℕ) : 0 < depth k :=
  Nat.clog_pos (by decide) (lt_of_lt_of_le (by decide : 1 < 2) (le_max_left _ _))

lemma depth_pow (k : ℕ) : k ≤ 2 ^ depth k :=
  (le_max_right 2 k).trans (Nat.le_pow_clog (by decide : 1 < 2) _)

variable (D : Type*) [Group D] [Fintype D] {I X Q G : Type*} [Group G] [MulAction D X]
variable [Fintype I] {L : I → X → Q} {K : I → Subgroup G} [∀ i, (K i).Normal]

private theorem correct_many [DecidableEq I] (hL : Symmetries D L)
    {g φ : X → G} {j : ℕ} (hp : Profile D g j φ) (hc : Compatible L K φ)
    {s : ℕ} (hs : ∀ S : Finset I, S.card = s → Ready D K S φ)
    (A : Finset (Finset I)) (hA : ∀ S ∈ A, S.card = s) :
    ∃ ψ : X → G, Profile D g j ψ ∧ Compatible L K ψ ∧
      (∀ S ∈ A, ∀ x, Stable D (joint K S) ψ x) ∧
      ∀ T : Finset I, s ≤ T.card → T ∉ A → ∀ x,
        QuotientGroup.mk' (joint K T) (ψ x) = QuotientGroup.mk' (joint K T) (φ x) := by
  induction A using Finset.induction_on with
  | empty => exact ⟨φ, hp, hc, by simp, fun _ _ _ _ => rfl⟩
  | @insert S A hS ih =>
    have hsc := hA S (Finset.mem_insert_self _ _)
    have hA' (T : Finset I) (hT : T ∈ A) := hA T (Finset.mem_insert_of_mem hT)
    obtain ⟨ψ, hp', hc', ht, hu⟩ := ih hA'
    have hr : Ready D K S ψ := by
      intro x u
      rw [hu S hsc.ge hS, hu S hsc.ge hS]
      exact hs S hsc x u
    obtain ⟨ξ, hp'', hc'', hs', hu'⟩ := correct D hL hp' hc' S hr
    have ne (T : Finset I) (h : s ≤ T.card) (hn : T ≠ S) : ¬ T ⊆ S :=
      fun hsub => hn (Finset.eq_of_subset_of_card_le hsub (hsc.le.trans h))
    refine ⟨ξ, hp'', hc'', ?_, ?_⟩
    · intro T hT x u
      rcases Finset.mem_insert.mp hT with rfl | h
      · exact hs' x u
      have hn := ne T (hA' T h).ge (fun e => hS (e ▸ h))
      rw [hu' T hn, hu' T hn, ht T h x u]
    · intro T hT hn x
      have h : T ≠ S ∧ T ∉ A := not_or.mp (mt Finset.mem_insert.mpr hn)
      exact (hu' T (ne T hT h.1) x).trans (hu T hT h.2 x)

variable [Finite X]

/-- Pass from all sets larger than s to all sets of size at least s. -/
theorem one_stage (hL : Symmetries D L) {g φ : X → G} {j : ℕ}
    (hp : Profile D g j φ) (hc : Compatible L K φ)
    {s : ℕ} (hs : 0 < s) (hw : ∀ x, Stable D (stage K s) φ x) :
    ∃ ψ : X → G, Profile D g (j + orbitCount D X * depth (Fintype.card I - s)) ψ ∧
      Compatible L K ψ ∧ ∀ x, Stable D (stage K (s-1)) ψ x := by
  classical
  obtain ⟨v, hp', hc', hv⟩ := repeat_sweep D _ hL hp hc hw (depth (Fintype.card I - s))
  have hr (S : Finset I) (h : S.card = s) : Ready D K S v := by
    subst s
    exact ready_of_stable D S _ (depth_pos _) (depth_pow _) hv
  let A := Finset.univ.powersetCard s (α := I)
  have ha (S : Finset I) : S ∈ A ↔ S.card = s := by simp [A, Finset.mem_powersetCard]
  obtain ⟨ψ, hp'', hc'', ht, hu⟩ := correct_many D hL hp' hc' hr A (fun S => (ha S).mp)
  refine ⟨ψ, hp'', hc'', fun x u => QuotientGroup.eq.mpr ?_⟩
  apply (stage_mem K).mpr
  intro T hT
  apply QuotientGroup.eq.mp
  change QuotientGroup.mk' (joint K T) _ = QuotientGroup.mk' (joint K T) _
  by_cases he : T.card = s
  · exact ht T ((ha T).mpr he) x u
  have hl : s < T.card := by omega
  have hn : T ∉ A := mt (ha T).mp he
  rw [hu T hl.le hn, hu T hl.le hn]
  exact quotient_mono ((derived_le _ _).trans (stage_le K hl)) (hv x u)

end CayleyGame
