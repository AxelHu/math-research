import CompactOrbit.Pairs
import CompactOrbit.Catalogue

/-!
# From the component formula to a single list for all targets

The normalized rate need only be constant when every exact partition agrees.
-/

namespace CompactOrbit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {I : Type*}

def Reads (G : Subgroup (E ≃ₗ[ℝ] E)) (D : I → Submodule ℝ E)
    (R : Submodule ℝ E → ℝ) : Prop :=
  ∀ Q W, Stable G Q → Stable G W → (∀ i, Q ≤ D i ↔ W ≤ D i) → R Q = R W

variable {G H : Subgroup (E ≃ₗ[ℝ] E)} {F R : Submodule ℝ E → ℝ}
  {D : I → Submodule ℝ E}

/-- Eliminating the intermediate plane costs nothing. -/
theorem replace_cost {P Q W : Submodule ℝ E} (V : Submodule ℝ E)
    (hqp : Q ≤ P) (hqw : Q ≤ W) (hp : F P = dim P - dim Q + R Q)
    (hr : R Q = R W) : cost R V W ≤ cost F V P := by
  have hproj := quotient_mono (show V ⊓ P ≤ P from inf_le_right) Q
  rw [inf_assoc, inf_eq_right.mpr hqp] at hproj
  have hdim : dim (V ⊓ Q) ≤ dim (V ⊓ W) := dim_mono (inf_le_inf le_rfl hqw)
  unfold cost
  linarith

/-- No minimizer, no countable reduction and no rate semicontinuity are assumed. -/
theorem exact_formula (p : Profile F) (b : OrbitBound G F) (c : ComponentInf G F R)
    (hd : ∀ i, Stable G (D i)) (hr : Reads G D R) :
    Formula F R (catalogue D) := by
  have hlow : ∀ V, ∀ W ∈ catalogue D, F V ≤ cost R V W := by
    intro V W hw
    apply (p.le_cost V W).trans
    exact add_le_add_right (c.upper (catalogue_stable hd W hw)) _
  refine ⟨hlow, ?_⟩
  intro V
  obtain ⟨P, hp, he⟩ := (b.formula p).attains V
  obtain ⟨Q, hq, hqp, hcost⟩ := c.attains p P hp
  obtain ⟨W, hw, hqw, hpart⟩ := catalogue_extension D Q
  have hrw := hr Q W hq (catalogue_stable hd W hw) hpart
  exact ⟨W, hw, le_antisymm (hlow V W hw) ((replace_cost V hqp hqw hcost hrw).trans_eq he.symm)⟩

theorem test_catalogue (p : Profile F) (b : OrbitBound G F) (c : ComponentInf G F R)
    (hd : ∀ i, Stable G (D i)) (hr : Reads G D R) (hHG : H ≤ G)
    (hpos : ∀ Q, Stable G Q → Q ≠ ⊥ → 0 < R Q) (V : Submodule ℝ E) :
    Strict H F V ↔ Avoids H V ∧ Incidence R (catalogue D) V := by
  have h0 := c.upper stable_bot
  rw [p.zero] at h0
  exact strict_iff hHG (catalogue_stable hd) (exact_formula p b c hd hr) p.cap h0
    (fun Q hq => hpos Q (catalogue_stable hd Q hq))

end CompactOrbit
