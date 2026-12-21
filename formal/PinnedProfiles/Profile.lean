import PinnedProfiles.TiltBound

/-! Allow the whole profile of regular capacities to depend on the observed pin and target. -/

noncomputable section
open Finset SpreadProjections
open scoped Classical

namespace PinnedProfiles


variable {Ω I : Type*} [Fintype Ω] [Fintype I]

/-- Root-dependent geometry. Only a product of the H-values is bounded.
The favourable event A can include a single pathwise noise test. -/
structure Profile (μ : Law Ω) (f : ℕ → Ω → I) (A : Ω → Prop)
    (ok : ℕ → Ω → Prop) (J : ℕ) (W : ℝ) (H : I → ℕ → ℝ) : Prop where
  one : ∀ t, 0 < μ.mass (fun x => f 0 x = t) → ∀ j < J, 1 ≤ H t j
  regular : ∀ t, 0 < μ.mass (fun x => f 0 x = t) → ∀ j < J, ∀ i,
    ((reached (f (j+1)) (fun x => (f 0 x = t ∧ A x) ∧ f j x = i ∧ ok j x)).card : ℝ) ≤ H t j
  product : ∀ t, 0 < μ.mass (fun x => f 0 x = t) → ∏ j ∈ range J, H t j ≤ W

def Leaves (μ : Law Ω) (f : ℕ → Ω → I) (A : Ω → Prop) (J : ℕ) (B : ℝ) : Prop :=
  ∀ x, A x → (μ.fibre (f 0) (f 0 x)).massAt (f J) x ≤ B

theorem compress_profile {μ : Law Ω} {f : ℕ → Ω → I}
    {A : Ω → Prop} {ok : ℕ → Ω → Prop} {J : ℕ} {W D B : ℝ} {H : I → ℕ → ℝ}
    (hp : Profile μ f A ok J W H) (hf : Fanout f J D) (hd : 1 ≤ D)
    (hl : Leaves μ f A J B) (hb : 0 ≤ B) (E : ℝ) :
    μ.mass (few A ok J E) ≤ B * 2^J * W * D ^ E := by
  apply root_compression μ (f 0) f A ok hb _ hp.product
  · intro t ht i hi
    obtain ⟨x,⟨⟨hx,hA⟩,_⟩,rfl⟩ := mem_reached.mp hi
    rw [← hx]
    exact hl x hA
  · intro t ht
    refine ⟨hp.one t ht,hd,fun _ _ hx hy => hx.1.trans hy.1.symm,hp.regular t ht,?_⟩
    intro j hj i
    refine le_trans ?_ (hf j hj i)
    exact_mod_cast card_le_card (reached_mono (f (j+1))
      (A := fun x => (f 0 x = t ∧ A x) ∧ f j x = i)
      (B := fun x => f j x = i) (fun _ hx => hx.2))

variable {Γ H K : Type*} [Fintype Γ] [Fintype H] [Fintype K]
  {J b : ℕ} (T : Tilt Ω I J) (R : Γ → ReverseTree Ω H K J b)

/-- All terms depend on the original path law and the deterministic tree
geometry. The tilt appears in eligibility, never in an assumed tail bound. -/
theorem finite_energy {B ε a u η G D L W M : ℝ}
    (admissible : Ω → Prop) (mid : ℕ → Ω → Prop)
    (hj : 0 < J) (hB : 0 < B) (hb : ∀ x, T.A J x ≤ B)
    (he : 0 < ε) (ha : 0 < a) (hu : 0 < u) (hη : 0 < η) (hh : η ≤ 1)
    (hm : ∀ x, T.E x → admissible x →
      count (range J) (fun i => ¬mid i x) ≤ η/3 * J)
    (hg : T.μ.mass (discarded T.E admissible) ≤ G)
    (hf : Fanout T.cell J D) (hd : 1 ≤ D) (hl : 1 ≤ L)
    (hleaf : Leaves T.μ T.cell (fun x => T.E x ∧ admissible x) J M) (hmass : 0 ≤ M)
    (hprof : ∀ hδ : 0 < T.delta, ∃ P, Profile T.μ T.cell (fun x => T.E x ∧ admissible x)
      (eligible T R hδ mid (1/(D*L)) ε a u) J W P) :
    T.delta ≤ max (4*B*(G + 2^J * (1/L) ^ (η/3*J) + M * 2^J * W * D ^ (η * J))/(η/3))
      (B * Real.exp (-(loss Γ b ε a u η) * J)) := by
  by_cases hδ : 0 < T.delta
  · obtain ⟨P,hp⟩ := hprof hδ
    exact energy_alternative T R hδ hj hB hb he ha hu hη hh hm hg
      (light_tail T.μ T.cell T.nested hf (zero_lt_one.trans_le hd) hl _)
      (compress_profile hp hf hd hleaf hmass _)
  · exact (le_of_not_gt hδ).trans (le_max_of_le_right (by positivity))

end PinnedProfiles
