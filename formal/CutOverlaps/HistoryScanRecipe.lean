import CutOverlaps.HistoryScanCross

/-! Parameters fixed before the report layer width. The
relative displacement of the two chosen prefixes is bounded
below by the same α at every layer. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components
variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}
    {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    {X Y Z : Type}

namespace Frame
open Disks
local notation "W" => RealMultipliers.word φ
variable {z x y d a τ : ℂ} {E α B t ε δ R S e : ℝ} {M : ℕ}

variable [Fintype A] (g : Ground F K D I V i r)
    {P Q B₀ O U V₀ : List A} {p : ℕ}

variable {c H u j : ℕ}
variable {L J : ℕ} {η : ℝ}

structure Recipe (g : Ground F K D I V i r) (α B η : ℝ) (H c J M : ℕ)
    (ε e S : ℝ) : Prop where
  threshold : c ≤ J
  live : 0 < α
  cost : 0 < η
  small : ε ∈ Icc 0 1
  fine : 0 < e
  nonneg : 0 ≤ S
  data : Budget g S M
  short : g.data.maximum*B*period c ≤ ε*‖r‖
  long : g.data.maximum*(2:ℝ)^(c+H) ≤ S*α
  read : Walk.expense M * (8*e) * g.data.maximum^2 ≤ η/8*α
  margin : ∀ j ≥ J, ∀ x ∈ K, closedBall x (period j) ⊆ I
  noise_le : ∀ j ≥ J, ∀ p ≥ J, noise g B (‖r‖^p) (period j) ≤ e
  price : ∀ j ≥ J, Walk.expense M*period j+8*ε ≤ η/8

variable (tune : Recipe g α B η H c J M ε e S)
include tune

theorem Recipe.pair (q : Pack A) (o : ℂ) (gap : Gap φ I O Q α B (period u))
    (hit : Clock.crossing c H u j (depth φ O B₀ r p))
    (late : J ≤ p) (large : J ≤ j) (good : Good q φ D η j)
    (fine : period L ≤ e*period u) :
    let success (k : ℕ) := Walk.Responds q.paths (q.point φ) o L (e*period u)
      (η/8/Walk.scale M) (W (clock O i k B₀)) (W (clock Q i k B₀))
    success p ∨ success (p+1) := by
  intro success
  let d := difference φ O Q 0
  let τ := factor φ O r (p+1) d
  have nz : d ≠ 0 := norm_pos_iff.mp ((mul_pos tune.live (period_pos _)).trans_le gap.low)
  have ne : τ ≠ 0 := factor_ne g O (p+1) nz
  obtain ⟨a,h,ha,line,test,high⟩ := good
  have unit : period j ≤ 1 := by
    rw [period,tolerance_nat]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have ready := column_data g tune.data (period_pos j) unit tune.small.1 tune.small.2 ne a ha
    (gap.short g hit tune.short) (gap.long g hit tune.nonneg tune.long)
  have u₀ := ready _ (first_controlled r) r g.base.small.le
  have u₁ := ready _ (second_controlled g.base.small.le) 1 (norm_one.le)
  have short (k) (hk : k = p ∨ k = p+1) :
      ∀ x ∈ I, ‖step φ O B₀ r k d x‖ ≤ period j := by
    intro x hx
    have small := mul_le_of_le_one_left (period_pos j).le tune.small.2
    rcases hk with rfl|rfl
    · rw [step,←previous g]
      exact (u₀.step x hx).trans small
    have a := (u₁.step x hx).trans small
    rw [tilt,one_mul] at a
    exact a
  have fits (k) (hk : k = p ∨ k = p+1) := gap.fits g k B₀ (period_pos j)
    (period_pos u) tune.live (tune.margin j large) (short k hk)
    (tune.noise_le j large k (by omega)) tune.read
  have fit₀ := fits p (Or.inl rfl)
  rw [step,←previous g] at fit₀
  have fit₁ := fits (p+1) (Or.inr rfl)
  have one : tilt φ B₀ τ 1 = step φ O B₀ r (p+1) d := by
    funext x
    rw [tilt,one_mul]
    rfl
  rw [show step φ O B₀ r (p+1) (difference φ O Q 0) = tilt φ B₀ τ 1 from one.symm] at fit₁
  have real (eq : D = 1) : τ.im = 0 := by
    refine factor_real g O _ eq ?_
    change (difference φ O Q 0).im = 0
    rw [difference,Complex.sub_im,(real_word g eq Q g.base.zero).1,
      (real_word g eq O g.base.zero).1,sub_zero]
  refine Walk.adjacent (a := a) u₀ u₁ test fit₀ fit₁ tune.data.one tune.small.2
    (g.base.sub.trans interior_subset) (tune.price j large) fine o
    (q.measurable g.base) (q.mem g.base) ?_ ?_
  · intro x hx
    exact span g a line ne real B₀ hx
  linarith only [high]

end Frame

end CutOverlaps.History.Sets.Scan
