import CutOverlaps.PlaceSelectWatchPass

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Watch
open DistinctPressure.PacketGain Shield

variable {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    [Fintype A] (d : Disks.Ground F K D I V i r)
    {α ε θ : ℝ} {M : ℕ} (a : Lens.Precision D (ε/10) θ)

/-- The required packet loss coefficient can be fixed before the
number of letters per packet, the length required to obtain a large
gate, the short-list threshold, and the choice of the fine exponent. -/
theorem detects (live : 1 ≤ M) (pos : 0 < ε) (small : ε < 1/2) (pa : 0 < α)
    (G : ℕ) :
    ∀ᶠ B : ℕ in atTop, ∀ L E R H₀ F₀ : ℕ, ∀ ζ : ℝ, 0 < ζ → ζ < 1/20 →
      ∀ᶠ n : ℕ in atTop, ∀ {X : Type*} [Fintype X] [Nonempty X] {μ : X → ℝ}
        {target : Target φ I M n X} {q : Pack A} {W : Plan φ I M} {l : ℕ}
        (s : Layout W target q μ l L),
        q.Contracts φ I (B*n) → q.Spread d.base n α E →
        (∀ N : ℕ, H₀*n ≤ N → Lens.Lists (q.seedLaw d.base) (Subtype.val : K → ℂ) N θ a.β) →
        q.Macro φ I K D (B*n) F₀ G R a.η →
        s.Detects d.base ε ζ 6 := by
  obtain ⟨c⟩ := Locate.atlas d
  obtain ⟨L₀,long,cap⟩ := Lens.precision_choice a M
  obtain ⟨V,h⟩ := exists_nat_gt ((↑(3*M+5:ℕ):ℝ)/α)
  have reach : (3*M+5:ℕ) ≤ α*(V+1:ℕ) :=
    (div_le_iff₀' pa).mp (h.le.trans (Nat.cast_le.mpr (Nat.le_succ _)))
  have low : 0 < ε/10 := by positivity
  filter_upwards [LongRow.eventually_many low (V+1+6) G L₀] with B big
  intro L E R H₀ F₀ ζ hz tiny
  have pc : 0 ≤ 2*d.data.maximum := by linarith only [d.data.large]
  filter_upwards [timing d c a low hz tiny long cap (Nat.succ_pos V) pc L B E R H₀ F₀]
    with n ready
  intro X fin ne μ target q W l s cost spread lists gates x hx
  exact s.pass d c a small pos live reach long le_rfl big.1 big.2.1 big.2.2
    cost spread lists gates (ready x hx)

end Watch

end CutOverlaps.History.Sets
