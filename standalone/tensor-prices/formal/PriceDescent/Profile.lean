module

public import PriceDescent.PathSlots
public import PriceDescent.Order
public import PriceDescent.Refinement
public import PriceWitt.Transport

/-! On a scalar path an order is nonlocal exactly when the blocks can
share a positive slot profile. At every such order the degree is retained
in full. Balanced refinements realize a prescribed cutoff. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Polar

open PhasePrices.Witt PhasePrices.Spectrum

variable {G H A J : Type*} [AddCommGroup G] [AddCommGroup H] [AddCommGroup A] [Fintype J]
variable {p a n d r : ℕ}

/-- Orders through d retain degree n even modulo arbitrary joint local
corrections. All higher orders are jointly local. -/
def Plateau (L : J → G →+ H) (f : G → A) (d n : ℕ) : Prop :=
  DegreeLT (n+1) f ∧ (¬ ∃ g, Local L g ∧ DegreeLT n (f-g)) ∧
    ∀ r : ℕ, 0 < r → DegreeLT (n+1) (dd r f) ∧
      (r ≤ d → ¬ ∃ g, Local (fun j => axes r (L j)) g ∧ DegreeLT n (dd r f-g)) ∧
      (d < r → Local (fun j => axes r (L j)) (dd r f))

theorem plateau_of_endpoints {L : J → G →+ H} {f : G → A}
    (hn : 0 < n) (hf : DegreeLT (n+1) f)
    (hs : ¬ ∃ g, Local (fun j => axes d (L j)) g ∧ DegreeLT n (dd d f-g))
    (ht : Local (fun j => axes (d+1) (L j)) (dd (d+1) f)) : Plateau L f d n := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact ⟨hf,fun h => hs (original_to_joint d h),fun r hr =>
    ⟨degree_dd hf,fun hle h => hs (joint_mono hr hle h),
      fun hgt => joint_local_mono (Nat.succ_pos _) hgt ht⟩⟩

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
variable {K : Type*} [Field K] [Fintype K] [hp : Fact p.Prime] [CharP K p]

/-- A high or low order can be tested by a single common-profile question.
This criterion applies to arbitrary arrays on the path. -/
theorem path_profile_iff (ha : Fintype.card K = p^a) (ha2 : 2 ≤ a) (d : ℕ)
    (w : Fin a → I → ℕ) (hw : ∀ b i, w b i < a) (c : J → Fin a × I → K)
    (hc : Witt.Path.Covers p w c) (hb : ∀ j, PathRow p w (c j))
    (b : Fin a) (ψ : K →+ UnitAddCircle) (hψ : ψ ≠ 0) :
    (¬ Local (fun j => axes d (formOf (c j))) (dd d (ψ ∘ blockValue p w b))) ↔
      ∃ k : Fin d → ℕ, (∀ j, 0 < k j) ∧ ∀ t, ∃ u, Witt.Path.Fits K p (w t) k u := by
  constructor
  · intro h
    by_contra! hn
    exact h (Witt.Path.path_difference ha ha2 hw hc hn ψ b)
  · rintro ⟨k,hk,h⟩
    exact nonlocal_of_no_representative (path_joint_degree ha w hw k hk h c hb b ψ hψ)

/-- At every nonlocal order the full number of factors is necessary. -/
theorem path_joint_exact (ha : Fintype.card K = p^a) (ha2 : 2 ≤ a) (d : ℕ)
    (w : Fin a → I → ℕ) (hw : ∀ b i, w b i < a) (c : J → Fin a × I → K)
    (hc : Witt.Path.Covers p w c) (hb : ∀ j, PathRow p w (c j))
    (b : Fin a) (ψ : K →+ UnitAddCircle) (hψ : ψ ≠ 0)
    (h : ¬ Local (fun j => axes d (formOf (c j))) (dd d (ψ ∘ blockValue p w b))) :
    DegreeLT (Fintype.card I + 1) (dd d (ψ ∘ blockValue p w b)) ∧
      ¬ ∃ g, Local (fun j => axes d (formOf (c j))) g ∧
        DegreeLT (Fintype.card I) (dd d (ψ ∘ blockValue p w b)-g) := by
  obtain ⟨k,hk,hu⟩ := (path_profile_iff ha ha2 d w hw c hc hb b ψ hψ).mp h
  exact ⟨degree_dd (degree_character _ (blockValue_degree _ _)),
    path_joint_degree ha w hw k hk hu c hb b ψ hψ⟩

/-- Realize the entire plateau for one fixed set of marked powers,
uniformly in the chosen block, nontrivial character and readout list. -/
theorem scalar_plateau [NeZero a] (ha : Fintype.card K = p^a)
    (hd : 0 < d) (hl : d < n) (hm : n ≡ d [MOD p-1]) (hu : n ≤ upper p a d) :
    ∃ w : Fin a → Fin n → ℕ, (∀ b i, w b i < a) ∧
      ∀ {J : Type*} [Fintype J] (c : J → Fin a × Fin n → K), Witt.Path.Covers p w c →
        (∀ j, PathRow p w (c j)) → ∀ (b : Fin a) (ψ : K →+ UnitAddCircle), ψ ≠ 0 →
          Plateau (fun j => formOf (c j)) (ψ ∘ blockValue p w b) d n := by
  have ha2 : 2 ≤ a := by
    have ha0 := NeZero.pos a
    by_contra! h
    obtain rfl : a = 1 := by omega
    simp [upper,weighed,evenMarks,rise] at hu
    omega
  have : NeZero n := ⟨by omega⟩
  obtain ⟨w,hw,_,hmiss,k,hk,hfit⟩ := profile_arrays hp.out.one_lt hd hl.le hm hu
  refine ⟨w,hw,?_⟩
  intro J _ c hc hb b ψ hψ
  have hlo : ¬ Local (fun j => axes d (formOf (c j))) (dd d (ψ ∘ blockValue p w b)) := by
    apply (path_profile_iff ha ha2 d w hw c hc hb b ψ hψ).mpr
    refine ⟨k,hk,fun t => ?_⟩
    obtain ⟨u,hu⟩ := hfit t
    refine ⟨u,fun j => ?_⟩
    convert! (ExponentsEq.iff_pos ha (hk j)).mpr (hu j) using 1
    exact Finset.sum_congr rfl fun i _ => by by_cases hi : u i = j <;> simp [hi]
  have hhi : Local (fun j => axes (d+1) (formOf (c j))) (dd (d+1) (ψ ∘ blockValue p w b)) := by
    apply Witt.Path.path_difference ha ha2 hw hc _ ψ b
    intro z hz
    obtain ⟨t,ht⟩ := hmiss z
    refine ⟨t,fun u hu => ht u fun j => (ExponentsEq.iff_pos ha (hz j)).mp ?_⟩
    convert! hu j using 1
    exact Finset.sum_congr rfl fun i _ => by by_cases hi : u i = j <;> simp [hi]
  have hlow := (path_joint_exact ha ha2 d w hw c hc hb b ψ hψ hlo).2
  have hup := degree_character ψ (blockValue_degree (p := p) w b)
  rw [Fintype.card_fin] at hlow hup
  exact plateau_of_endpoints (hd.trans hl) hup hlow hhi

end PhasePrices.Polar
