import HolomorphicOverlaps.PlaneState

/-!
# The output component and the revealed symbol determine the input component
-/

noncomputable section
namespace HolomorphicOverlaps.History
open AnalyticOverlaps.Field AnalyticOverlaps.Guard Set

variable {ι I U : Type*} {Ω O K : Set ℂ} {φ : ι → ℂ → ℂ}
  {δ r : ℝ} {k d : ℕ} {E : I → Prop} {p q : I → I}
  {P Q : I → ℂ → ℂ} {C N : Cut I} {sym : I → U}

def Equations (E : I → Prop) (K : Set ℂ) (φ : ι → ℂ → ℂ)
    (sym : I → U) (P Q : I → ℂ → ℂ) (d : ℕ) : Prop :=
  ∀ i, E i → ∀ j, E j → sym i = sym j →
    ∃ w v : List ι, w.length = d ∧ v.length = d ∧
      ∀ x ∈ K, P i (word φ w x) = word φ v (Q i x) ∧
        P j (word φ w x) = word φ v (Q j x)

theorem Monitor.back [Fintype I] (g : Monitor Ω O K φ)
    (hP : ∀ i, E i → State O (P i) δ) (hQ : ∀ i, E i → State O (Q i) δ)
    (hd : δ ≤ 1/2) (hs : δ ≤ g.slack) (he : Equations E K φ sym P Q d)
    (hC : Binning E p P K ((1/2 : ℝ)^k) C) (hN : Binning E q Q K r N)
    (hu : g.gain^d * ((views E Q K).card * r) ≤ (1/2 : ℝ)^(g.price^d * k)) :
    ∀ i, E i → ∀ j, E j → sym i = sym j → N.label i = N.label j →
      C.label i = C.label j := by
  intro i hi j hj hsym hnext
  obtain ⟨w, v, hw, hv, hx⟩ := he i hi j hj hsym
  have hf := (hP j hj).difference (hP i hi) hd
  refine hC.nearby i hi j hj
    (Propagation.Reach.through_word g.domain.letters g.transmit w _ hf k ?_)
  rintro _ ⟨x, hx', rfl⟩
  obtain ⟨h₁, h₂⟩ := hx x hx'
  have ht := g.word_lip v ((hQ j hj).images g hs hx') ((hQ i hi).images g hs hx')
  rw [hv] at ht
  rw [hw, h₁, h₂]
  have ha := zero_le_one.trans g.unit
  exact (ht.trans (mul_le_mul_of_nonneg_left (hN.span i hi j hj hnext x hx')
    (by positivity))).trans hu

end HolomorphicOverlaps.History
