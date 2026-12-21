import PhaseScales.SeparatedSequence
import PhaseScales.SevenBasis
import PhaseScales.SevenPowers

/-!
# Results for the seven cubic readouts

The quantitative order bounds are in `three_scales`.
The other main statements are `middleEquiv`, `pair_independent`,
`not_grouped`, `odd_power_order`, `even_power_order`, and `separated_sequence`.
This development does not import a finite classification of permutations.
-/

namespace PhaseScales.Seven

open PhaseDetection PhaseDetection.Glue PhaseDetection.MDS

variable {p : ℕ} [Fact p.Prime] {ψ : AddChar (ZMod p) ℂ}

def detects (Q : QuadraticForm (ZMod p) (Cubic p)) (ψ : AddChar (ZMod p) ℂ) (k : ℕ) : Prop :=
  ∃ π τ : Fin 7 → Equiv.Perm (Fin k),
    moment (readout p) Q π τ ψ 1 ≠ moment (readout p) Q π τ ψ 0

noncomputable def firstDetection (Q : QuadraticForm (ZMod p) (Cubic p))
    (ψ : AddChar (ZMod p) ℂ) : ℕ := sInf {k | detects Q ψ k}

/-- Locality with arbitrary unit phases, and the actual minimum
moment order of every nonlocal quadratic form. -/
theorem detection_result (hp : 5 < p) (hψ : ψ.IsPrimitive)
    (Q : QuadraticForm (ZMod p) (Cubic p)) :
    Hidden (readout p) Q ∧
    (Local.Products (readout p) (ψ ∘ Q) ↔ Q ∈ squareSpace (readout p)) ∧
    (¬ Local.Products (readout p) (ψ ∘ Q) → detects Q ψ 3 ∧ firstDetection Q ψ = 3) := by
  obtain ⟨hh,hl,hs,hw⟩ :=
    ((full hp).three_copy_theorem (by decide) (odd_char hp) hψ).2 Q
  refine ⟨hh,hl,fun hn => ?_⟩
  obtain ⟨π,_,_,hd⟩ := hw hn
  have he : detects Q ψ 3 := ⟨π,π,hd⟩
  refine ⟨he, le_antisymm (Nat.sInf_le (s := {k | detects Q ψ k}) he) ?_⟩
  have hmin : detects Q ψ (firstDetection Q ψ) :=
    Nat.sInf_mem (s := {k | detects Q ψ k}) ⟨3,he⟩
  obtain ⟨π,τ,hd⟩ := hmin
  by_contra! hlt
  exact hd (hs _ (by omega) π τ)

/-- Both specified phases individually have the fixed detection order,
irrespective of their mutual distinguishing orders. -/
theorem firstDetection_twist (hp : 5 < p) (hψ : ψ.IsPrimitive) (z : ZMod p) :
    firstDetection (twist z) ψ = 3 := by
  obtain ⟨_,hl,hw⟩ := detection_result hp hψ (twist z)
  exact (hw (mt hl.mp (twist_nonlocal hp z))).2

end PhaseScales.Seven
