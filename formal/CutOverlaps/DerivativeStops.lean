import CutOverlaps.StopFraction

/-! First derivative hits on a single high-probability set. The
same continuation threshold works for every horizon, for any
horizontal subset of the tested levels and for any multiplier in
the chosen interval. The quantitative probability estimate before
restricting to the set is also included. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Continuations
open Phase

variable {A 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] {g : A → 𝕜 → 𝕜} {Z : Set 𝕜}
    (d : Distortion.Data g Z) (live : Z.Nonempty)

include d live in
theorem derivative_stops (p : Process A) (hp : p.Positive) {β₀ : ℝ} (positive : 0 < β₀) :
    ∃ B : ℕ, 0 < B ∧
    (∀ β ∈ Ico β₀ 1, ∀ x : Path A, ∀ L u : ℕ, u ≤ L →
      stop (scale g Z x) β u ≤ B*(L+1) ∧
      scale g Z x (stop (scale g Z x) β u) ≤ β*period u ∧
      ∀ i < stop (scale g Z x) β u, β*period u < scale g Z x i) ∧
    ∀ a : ℕ, ∀ δ ε : ℝ, 0 < δ → 0 < ε →
      ∃ κ : ℝ, 0 < κ ∧ ∃ G : Set (Path A), MeasurableSet G ∧ p.law.real Gᶜ < ε ∧
        ∀ β ∈ Ico β₀ 1, ∀ L : ℕ, ∀ U : Finset ℕ, U ⊆ Finset.range (L+1) →
          (∫ x, ((failures p a κ (scale g Z x) β U x).card:ℝ) ∂p.law) ≤
            ε * (((L+1:ℕ):ℝ) * δ) ∧
          ∀ x ∈ G, ((failures p a κ (scale g Z x) β U x).card:ℝ) ≤ ((L+1:ℕ):ℝ) * δ := by
  obtain ⟨B,size,window⟩ := linear_window d live positive
  have reached (β) (hβ : β₀ ≤ β) (x : Path A) (L u : ℕ) (le : u ≤ L) :
      scale g Z x (B*(L+1)) ≤ β*period u :=
    (window x L u le).trans (mul_le_mul_of_nonneg_right hβ (period_pos u).le)
  refine ⟨B,size,fun β hβ x L u le => stopped (reached β hβ.1 x L u le),?_⟩
  intro a δ ε tiny small
  obtain ⟨D,slow⟩ := derivative_drop d live
  obtain ⟨η,freq,budget⟩ := choose_frequency B D tiny
  obtain ⟨κ,hκ,E,G,mE,mG,eE,eG,often,supply⟩ := all_prefixes p hp a freq small
  refine ⟨κ,hκ,G,mG,eG,?_⟩
  intro β hβ L U sub
  have nonneg := (positive.trans_le hβ.1).le
  have bounds := fixed_window mE eE.le supply often slow nonneg U
    (fun x u _ => not_yet live g x nonneg hβ.2 u)
    (fun x u hu => reached β hβ.1 x L u (Nat.le_of_lt_succ (Finset.mem_range.mp (sub hu))))
  exact ⟨bounds.1.trans (mul_le_mul_of_nonneg_left (budget L) small.le),
    fun x hx => (bounds.2 x hx).trans (budget L)⟩

end CutOverlaps.Continuations
