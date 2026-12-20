import HolomorphicOverlaps.PlaneApply

/-!
# From the unconditioned input law to a paid step on the return event
-/

noncomputable section
namespace HolomorphicOverlaps.History
open AnalyticOverlaps.Guard Set

variable {ι I : Type*} {U : Type} {Ω O K : Set ℂ} {φ : ι → ℂ → ℂ}
  [Fintype I] [DecidableEq I] [Nonempty I] [DecidableEq U]
  {w₀ : I → ℝ} {E : I → Prop} {p q : I → I} {P Q : I → ℂ → ℂ}
  {m k l M d : ℕ} {c : Coding ι U m} {δ σ α μ : ℝ} {C N : Cut I} {active : Prop}

theorem Monitor.pay (g : Monitor Ω O K φ)
    (h : Change (closure Ω) (closure Ω) φ c α μ w₀ E p q P Q d active)
    (hP : ∀ i, E i → State O (P i) δ) (hQ : ∀ i, E i → State O (Q i) δ)
    (hd : δ ≤ 1/2) (hs : δ ≤ g.slack) (hσ : δ ≤ σ) (hd' : 0 < d)
    (hC : Binning E p P K ((1/2 : ℝ)^(g.width M*k)) C)
    (hN : Binning E q Q K ((1/2 : ℝ)^(g.width M*l)) N)
    (hu : ((views E P K).card : ℝ) ≤ 2^k)
    (hv : g.gain^d * (views E Q K).card ≤ (2:ℝ)^l)
    (hk : 0 < k) (hM : 0 < M) (hl : (2*g.price)^d*k ≤ l) (hμ : (1/2 : ℝ)^k ≤ μ) :
    Packet.Paid Ω K φ c α σ M w₀ E C N active := by
  cases h with
  | other hn t he =>
    obtain ⟨T, -, -⟩ := t.transition hC.input hN.input
      (g.restore hP hQ hd hs hd' hC hN hv hM hl he)
    exact .other hn T
  | marked t hmin hlen step motion =>
    have he := common_equations (Subset.rfl) t.symbol hlen step
    obtain ⟨T, hs', ht⟩ := t.transition hC.input hN.input
      (g.restore hP hQ hd hs hd' hC hN hv hM hl he)
    have hpr := g.price_pos
    have hkl := (Nat.le_mul_of_pos_left k (show 0 < (2*g.price)^d by positivity)).trans hl
    have hv' : ((views E Q K).card : ℝ) ≤ 2^l :=
      (le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_pow₀ g.unit)).trans hv
    refine .marked T (by rw [ht]; exact hmin) P Q (g.expose*k) (Nat.mul_pos g.expose_pos hk)
      ⟨by positivity, g.show_cell hC hP hd hσ hu le_rfl, g.show_cell hN hQ hd hσ hv' hkl, ?_⟩
      (fun i hi => g.motion (hQ i hi) hd hμ (motion i hi))
    rw [hs']
    exact fun i hi x hx => step i hi x (subset_closure hx)

end HolomorphicOverlaps.History
