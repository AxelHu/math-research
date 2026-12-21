import CutOverlaps.MomentBound

/-! If each conditioning row that meets a good event has a
uniformly short list of possible outputs, then the conditional
output information has a bounded exponential moment there. -/

noncomputable section
open Set MeasureTheory Filter
open scoped Classical
namespace CutOverlaps.Cells

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Cells Ω} {B : Set Ω} {M : ℕ}

def ShortRows (X Y : Cells Ω) (B : Set Ω) (M : ℕ) :=
  ∀ x ∈ B, ∃ L : Finset (Set Ω), L.card ≤ M ∧ ∀ y ∈ Y.atPoint x, X.atPoint y ∈ L

def fallback (μ : Measure Ω) (X Y : Cells Ω) (B : Set Ω) (x : Ω) :=
  if (Y.atPoint x ∩ B).Nonempty then 0 else score μ univ X Y x

theorem ShortRows.quote (rows : ShortRows X Y B M) (pos : 0 < M) :
    Quote μ X Y M (fallback μ X Y B) := by
  constructor
  · intro x y hy
    rw [fallback,fallback,Y.stable hy.1,(Known.score μ X Y) x y hy]
  intro x
  by_cases good : (Y.atPoint x ∩ B).Nonempty
  · obtain ⟨z,hz,hB⟩ := good
    obtain ⟨L,card,seen⟩ := rows z hB
    let q := fun U => if U ∈ L then (1:ℝ) else 0
    refine ⟨q,fun U => by unfold q; split <;> norm_num,?_,?_⟩
    · unfold q
      rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
      exact Nat.cast_le.mpr ((Finset.card_le_card (t := L)
        (fun _ h => (Finset.mem_filter.mp h).2)).trans card)
    intro y hy _
    have h : X.atPoint y ∈ L := seen y (by rwa [Y.stable hz])
    have hit : (Y.atPoint y ∩ B).Nonempty := by rw [Y.stable hy]; exact ⟨z,hz,hB⟩
    simp [fallback,hit,codeWeight,q,h]
  obtain ⟨q,nn,price,valid⟩ :=
    (Quote.exact_row μ X (show Y.refines Y from fun _ => Subset.rfl)).priced x
  refine ⟨q,nn,price.trans (by exact_mod_cast pos),?_⟩
  intro y hy live
  rw [fallback,Y.stable hy,if_neg good]
  exact valid y hy live

theorem ShortRows.moment (rows : ShortRows X Y B M) (pos : 0 < M) :
    Moment μ (fun x => score μ univ X Y x - fallback μ X Y B x) M := by
  have q := rows.quote (μ := μ) pos
  refine ⟨_,q.known.integrable μ,?_,ae_of_all _ fun _ => le_rfl⟩
  simpa only [one_mul,integral_const,probReal_univ,one_smul] using
    q.weighted (Known.const _ 1) (fun _ => zero_le_one)

end CutOverlaps.Cells
