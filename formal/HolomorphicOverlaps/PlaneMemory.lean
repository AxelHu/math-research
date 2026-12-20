import HolomorphicOverlaps.PlaneSettle

/-!
# The state is determined by the revealed history

Determinism follows from the original word identities, injectivity
and the initial condition. No choice of an inverse branch on the
whole ambient set enters the statement.
-/

noncomputable section
namespace HolomorphicOverlaps.History
open AnalyticOverlaps.Guard AnalyticOverlaps.Field Set

variable {ι I : Type*} {U : Type} {Ω O K : Set ℂ} {φ : ι → ℂ → ℂ}
  {w₀ : I → ℝ} {E : I → Prop} {p q : I → I} {P Q : I → ℂ → ℂ}
  {m d : ℕ} {c : Coding ι U m} {δ α μ : ℝ} {active : Prop}

lemma Monitor.full (g : Monitor Ω O K φ)
    (hP : ∀ i, E i → State O (P i) δ) (hd : δ ≤ 1/2)
    (h : Knows E p P K) : Knows E p P Ω := by
  intro i hi j hj hp x hx
  have hh : Propagation.UnitBound O (fun z => P i z - P j z) :=
    (hP i hi).difference (hP j hj) hd
  have ht (k : ℕ) : ‖P i x - P j x‖ ≤ (1/2 : ℝ)^k := by
    refine g.read (fun z => P i z - P j z) hh k ?_ x (subset_closure hx)
    intro z hz
    have he : P i z = P j z := h i hi j hj hp hz
    simp only [he, sub_self, norm_zero]
    positivity
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  by_contra! hn
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one hn (by norm_num : (1/2 : ℝ) < 1)
  exact hk.not_ge (ht k)

variable [Fintype I] [DecidableEq I] [DecidableEq U]

lemma Monitor.proceed (g : Monitor Ω O K φ) {V : Type} [DecidableEq V]
    (t : Reveal w₀ p q V) (he : Equations E (closure Ω) φ t.symbol P Q d)
    (hQ : ∀ i, E i → State O (Q i) δ) (hs : δ ≤ g.slack)
    (h : Knows E p P Ω) : Knows E q Q K := by
  intro i hi j hj hq x hx
  obtain ⟨ht, hp⟩ := t.refines i j hq
  obtain ⟨w, v, -, -, hw⟩ := he i hi j hj ht
  have hz := g.subset hx
  obtain ⟨ha,hb⟩ := hw x (subset_closure hz)
  exact word_injective g.domain.letters g.domain.injective v
    (g.domain.sub ((hQ i hi).images g hs hx)) (g.domain.sub ((hQ j hj).images g hs hx))
    (ha.symm.trans ((h i hi j hj hp (word_maps g.domain.maps w hz)).trans hb))

theorem Monitor.next (g : Monitor Ω O K φ)
    (h : Change (closure Ω) (closure Ω) φ c α μ w₀ E p q P Q d active)
    (hP : ∀ i, E i → State O (P i) δ) (hQ : ∀ i, E i → State O (Q i) δ)
    (hd : δ ≤ 1/2) (hs : δ ≤ g.slack) (hp : Knows E p P K) : Knows E q Q K := by
  cases h with
  | other _ t he => exact g.proceed t he hQ hs (g.full hP hd hp)
  | marked t _ hlen step _ =>
    exact g.proceed t (common_equations Subset.rfl t.symbol hlen step) hQ hs (g.full hP hd hp)

end HolomorphicOverlaps.History
