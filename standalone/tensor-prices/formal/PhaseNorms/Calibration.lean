module

public import PhaseNorms.Slopes

/-! A single full price separating an arbitrary invisible pair after every label is fixed. -/

@[expose] public section
noncomputable section
namespace PhasePrices

open Real Filter Topology Set

variable {T : Type*} [CommMonoid T] {S : Model T}

variable {M : Submonoid T} {L : M → T → ℝ}
    {I D : Type*} [DecidableEq I] [Fintype I]
    {γ : Finset I → D → M} {w : D → ℝ}

/-- The hypotheses on the probes come from joint product-vector tests.
    The conclusion is a single price on the whole model, not a scalar
    assignment only on M. -/
theorem calibrated (hp : ProjectionData S M L) (hs : Realizable S)
    (hd : LabelData S M I D γ w) (hm : 2 ≤ Fintype.card I)
    (h : Finset I → M → ℝ)
    (hh : ∀ B, NormWires.Admissible (fun x y : M => logRate S x y) (h B))
    (hw : ∀ A, 2 ≤ A.card → ∀ k B, h B (γ A k) = if A ⊆ B then 0 else w k)
    (x y : M) (he : ∀ B, h B x = h B y) :
    ∃ f : T → ℝ, Price S f ∧
      (∀ A, 2 ≤ A.card → ∀ k, f (γ A k) = 0) ∧
      f y - f x = logRate S x y / NormWires.budget (Fintype.card I) := by
  obtain ⟨g,hg,hgap⟩ := (hs.dual x y).1
  have eg := hp.restrict hs hg
  obtain ⟨a,ha,hga⟩ := hd.slopes eg
  obtain ⟨p,hp',hz,eq⟩ := NormWires.eliminate_family γ w a hm eg hh ha hga hw
  obtain ⟨f,hf,hfe⟩ := hp.extend hs hp'
  refine ⟨f,hf,fun A hA k => (hfe _).trans (hz A hA k), ?_⟩
  rw [hfe, hfe, eq x y he, hgap]

/-- A finite-order ambiguity survives every positive real multiplicative price. -/
theorem torsion_price {f : T → ℝ} (hf : Price S f) (x y : T)
    {n : ℕ} (hn : 0 < n) (h : S.step (x ^ n) (y ^ n)) (k : S.step (y ^ n) (x ^ n)) :
    f x = f y := by
  have he := le_antisymm (hf.mono k) (hf.mono h)
  rw [hf.mul.stable, hf.mul.stable] at he
  exact mul_left_cancel₀ (Nat.cast_pos.mpr hn : (0:ℝ) < n).ne' he

end PhasePrices
