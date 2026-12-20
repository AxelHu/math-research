import HolomorphicOverlaps.PlaneBits

/-!
# Actual entries of a history

An ordinary entry can carry different words on the two sides.
Only a marked entry requires a common symbol, a full block law
and a lower bound on the outgoing displacement.
-/

noncomputable section
namespace HolomorphicOverlaps.History
open AnalyticOverlaps.Guard AnalyticOverlaps.Field Set

variable {ι I : Type*} {U : Type} {Ω K : Set ℂ} {φ : ι → ℂ → ℂ}
  {m d : ℕ} {c : Coding ι U m} {α μ : ℝ}
  [Fintype I] [DecidableEq I] [DecidableEq U] {w₀ : I → ℝ} {E : I → Prop}
  {p q : I → I} {P Q : I → ℂ → ℂ} {active : Prop}

def Reveal.fixed (w₀ : I → ℝ) (p : I → I) : Reveal w₀ p p Unit where
  symbol _ := ()
  law _ := 1
  positive _ := zero_lt_one
  independent u x := by cases u; simp [joint, aggregate]
  refines _ _ h := ⟨rfl, h⟩

inductive Change (Ω K : Set ℂ) (φ : ι → ℂ → ℂ) (c : Coding ι U m)
    (α μ : ℝ) (w₀ : I → ℝ) (E : I → Prop) (p q : I → I) (P Q : I → ℂ → ℂ)
    (d : ℕ) (active : Prop) : Prop where
  | other (h : ¬ active) {V : Type} [Fintype V] [DecidableEq V]
      (t : Reveal w₀ p q V) (he : Equations E K φ t.symbol P Q d)
  | marked (t : Reveal w₀ p q U) (hmin : ∀ i, α ≤ t.law i) (hlen : m = d)
      (step : ∀ i, E i → ∀ z ∈ Ω,
        P i (c.map φ (t.symbol i) z) = c.map φ (t.symbol i) (Q i z))
      (motion : ∀ i, E i → ∃ x ∈ K, μ < ‖Q i x - x‖)

lemma Change.fixed (h : ¬ active) (w v : List ι) (hw : w.length = d) (hv : v.length = d)
    (he : ∀ i, E i → ∀ z ∈ K, P i (word φ w z) = word φ v (Q i z)) :
    Change Ω K φ c α μ w₀ E p p P Q d active := by
  exact .other h (.fixed w₀ p) fun i hi j hj _ =>
    ⟨w, v, hw, hv, fun z hz => ⟨he i hi z hz, he j hj z hz⟩⟩

omit [Fintype I] [DecidableEq I] [DecidableEq U] in
lemma common_equations (hk : K ⊆ Ω) (sym : I → U) (hlen : m = d)
    (he : ∀ i, E i → ∀ z ∈ Ω, P i (c.map φ (sym i) z) = c.map φ (sym i) (Q i z)) :
    Equations E K φ sym P Q d := by
  intro i hi j hj hs
  have hl := (c.length (sym i)).trans hlen
  refine ⟨c.decode (sym i), c.decode (sym i), hl, hl, ?_⟩
  intro z hz
  refine ⟨he i hi z (hk hz), ?_⟩
  rw [hs]
  exact he j hj z (hk hz)

end HolomorphicOverlaps.History
