import HolomorphicOverlaps.PlaneReadout

/-!
# Sufficient budgets for one real entry
-/

noncomputable section
namespace HolomorphicOverlaps.History
open AnalyticOverlaps.Guard Set

variable {ι I : Type*} {Ω O K : Set ℂ} {φ : ι → ℂ → ℂ}
  [Fintype I] {E : I → Prop} {p q : I → I} {P Q : I → ℂ → ℂ}
  {k l M d : ℕ} {δ σ : ℝ} {C N : Cut I}

lemma Monitor.show_cell (g : Monitor Ω O K φ)
    (hC : Binning E p P K ((1/2 : ℝ)^(g.width M*l)) C)
    (hP : ∀ i, E i → State O (P i) δ) (hd : δ ≤ 1/2) (hσ : δ ≤ σ)
    (hu : ((views E P K).card : ℝ) ≤ 2^l) (hl : k ≤ l) :
    Cell E C.label P Ω σ ((1/2 : ℝ)^(M*(g.expose*k))) := by
  apply hC.cell g hP hd hσ
  unfold Monitor.width
  rw [← mul_assoc M, ← mul_assoc g.expose (M * g.expose) k]
  exact display hu hl

lemma Monitor.restore (g : Monitor Ω O K φ)
    (hP : ∀ i, E i → State O (P i) δ) (hQ : ∀ i, E i → State O (Q i) δ)
    (hd : δ ≤ 1/2) (hs : δ ≤ g.slack) (hd' : 0 < d)
    (hC : Binning E p P K ((1/2 : ℝ)^(g.width M*k)) C)
    (hN : Binning E q Q K ((1/2 : ℝ)^(g.width M*l)) N)
    (hv : g.gain^d * (views E Q K).card ≤ (2:ℝ)^l)
    (hM : 0 < M) (hl : (2*g.price)^d*k ≤ l)
    {V : Type} {sym : I → V} (he : Equations E (closure Ω) φ sym P Q d) :
    ∀ i, E i → ∀ j, E j → sym i = sym j → N.label i = N.label j →
      C.label i = C.label j := by
  refine g.back (d := d) hP hQ hd hs ?_ hC hN ?_
  · intro i hi j hj h
    obtain ⟨w,v,hw,hv,he'⟩ := he i hi j hj h
    exact ⟨w,v,hw,hv,fun z hz => he' z (subset_closure (g.subset hz))⟩
  rw [← mul_assoc]
  exact step_budget hv (Nat.mul_pos g.expose_pos (Nat.mul_pos hM g.expose_pos)) hd' hl

end HolomorphicOverlaps.History
