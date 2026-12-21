import CutOverlaps.ReturnLists

/-! The imported geometric estimate is a plain upper bound on
the number of completions by actual length-ℓ words. It involves
no probability process, entropy, typical set or ambiguity event. -/

noncomputable section
open Set MobiusOverlaps.Cuts DependentOverlaps.Reveal
open scoped Classical
namespace CutOverlaps.Components
open Slots

variable {A X Y : Type*} [MetricSpace X] [MetricSpace Y] [CompactSpace X] [Fintype A]
    {f : A → Action X} {g : Extension f Y} {B c₀ : ℝ} {N n ℓ r a K : ℕ}

def CountsAt (g : Extension f Y) (B c₀ : ℝ) (N n ℓ r a K : ℕ) : Prop :=
  let s := (K+1)*n
  ∀ t, spanLength n s (t+2) ≤ N → ∀ w : Alternatives A n t,
    ∀ S ⊆ guardSlots a K t, ∀ anchor,
      ((fillings ℓ r S anchor (successful g B N n s t w)).card:ℝ) /
        ((Fintype.card A:ℝ)^ℓ)^S.card ≤ (2:ℝ)^(-c₀ * S.card)

def SectionLaw (g : Extension f Y) (B c₀ : ℝ) (ℓ : ℕ) : Prop :=
  ∃ L : ℕ, ∀ N n, L ≤ n → n ≤ N → ∀ r a K, 0 < r → 0 < a → 8 ≤ K →
    n = a*rawLength ℓ r → CountsAt g B c₀ N n ℓ r a K

def CountsAt.tests (h : CountsAt g B c₀ N n ℓ r a K) :
    ReturnSections A (Word A ℓ) (↥(positions r) → Word A ℓ) n a K (fair A ℓ)
      (attenuation c₀) where
  test t w v := if spanLength n ((K+1)*n) (t+2) ≤ N then
      attainable ℓ r (slots a K t) (successful g B N n ((K+1)*n) t w) v else ∅
  sections := by
    intro t w v
    split
    · exact from_fillings (h t (by assumption) w) v
    · intro S _ u
      simpa [fiber] using pow_nonneg (Real.exp_pos (-(c₀ * Real.log 2))).le S.card

theorem CountsAt.detect (h : CountsAt g B c₀ N n ℓ r a K)
    {t : ℕ} {w : Alternatives A n t} {x : Path A}
    (len : spanLength n ((K+1)*n) (t+2) ≤ N)
    (good : x ∈ successful g B N n ((K+1)*n) t w) :
    x ∈ h.tests.accepts (chosen ℓ r) (surroundings ℓ r) (rawLength ℓ r) t w := by
  simp only [ReturnSections.accepts,Set.mem_setOf_eq,tests,if_pos len]
  exact attained.mpr ⟨x,good,rfl,rfl⟩

end CutOverlaps.Components
