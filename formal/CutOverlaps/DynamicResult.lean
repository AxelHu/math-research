import CutOverlaps.DynamicTail

/-! A finite-price criterion at the borderline β per source
letter. No continuity in direction, simultaneous high-rebate
word set or uniform bound on information is assumed. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter
open scoped Classical Function
namespace CutOverlaps.Dictionary.Past.Dynamic
open Finset
open Transfer Packet Components Phase
variable {A K : Type*} [Fintype K] [Nonempty A] [Fintype A]
    {s : A → RatioMark K} {c : A → Space K}
    (r : ClockRange s) (norm : Layout.normalized s c)
variable [MeasurableSpace A] [MeasurableSingletonClass A] (p : Process A)

/-- The high tier and its mass precede every approximation.
An unbounded sequence of usable lengths suffices for each
choice of lower tier and error probability. -/
def twoPrices (s : A → RatioMark K) (c : A → Space K) (β : ℝ) :=
  ∃ B q : ℝ, β < B ∧ 0 < q ∧
  ∀ γ : ℝ, lowerTier β γ → ∀ ε : ℝ, 0 < ε →
    ∃ H : ℝ, 0 ≤ H ∧ ∀ N : ℕ, ∃ a : ℕ, N ≤ a ∧
      ∃ (d : ℕ) (b : Axis K → Word A a → ℝ),
        twoTails p γ B q ε b ∧ fits s c d (price p H b)

theorem twoPrices.projected {R : ℝ} (nn : 0 ≤ R)
    (input : twoPrices p s c (R * Natural.chi p s)) :
    ∃ w : ℝ, R < w ∧ projectedTail p r norm w := by
  obtain ⟨B,q,gap,mass,blocks⟩ := input
  have chi := positive_clock p r
  obtain ⟨γ,ζ,tier,gain,profit⟩ :=
    profitable (ι := Axis K) p (mul_nonneg nn chi.le) gap mass
  obtain ⟨w,above,room⟩ := exists_between ((lt_div_iff₀ chi).mpr gain)
  have pw := nn.trans_lt above
  refine ⟨w,above,?_⟩
  intro t lt η pos
  rcases lt_or_ge t 0 with neg|nt
  · exact projectedTail.of_nonpositive p r norm le_rfl t neg η pos
  have third : 0 < η/3 := by positivity
  obtain ⟨ε,pe,earns⟩ := profit (η/3) third
  obtain ⟨H,nh,tables⟩ := blocks γ tier ε pe
  obtain ⟨N,ht⟩ := eventually_atTop.1
    (time_budget p r pw ((lt_div_iff₀ chi).mp room) H)
  obtain ⟨a,large,d,b,tails,fit⟩ := tables N
  obtain ⟨live,L,pl,speed,slack⟩ := ht a large
  have e : t*L < w*L := mul_lt_mul_of_pos_right lt (Nat.cast_pos.mpr pl)
  have bound := net_tail r norm p live nh pl speed nt
    (ζ := ζ) (by linarith only [slack,e]) fit third (earns a live b tails)
  filter_upwards [bound] with k h v hv
  exact (h ⟨v,hv⟩).trans_eq (by ring)

open StationaryCut Layout
variable [Nonempty K] {α : ℝ}

theorem twoPrices.result (hp : p.Positive) (ha : 0 ≤ α)
    (exactDim : Ball.Exact (Natural.image r norm p) α)
    (zero : rateOf s p ≤ 0)
    (input : 1 ≤ α → twoPrices p s c ((α-1) * Natural.chi p s)) :
    (∃ δ : ℝ, 0 < δ ∧ SmallProjection hp r c δ) ∧ AbsoluteRare hp r c := by
  rcases lt_or_ge α 1 with low|high
  · exact projected_result hp r norm ha exactDim zero (sub_neg.mpr low)
      (projectedTail.of_nonpositive p r norm le_rfl)
  obtain ⟨w,gt,tail⟩ := twoPrices.projected r norm p (sub_nonneg.mpr high) (input high)
  exact projected_result hp r norm ha exactDim zero gt tail

end CutOverlaps.Dictionary.Past.Dynamic
