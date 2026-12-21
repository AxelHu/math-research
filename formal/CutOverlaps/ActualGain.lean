import CutOverlaps.UniformGain
import CutOverlaps.RareBudget

/-! The actual random schedule. The pointwise statement is uniform in
all offsets and all physical shifts. The averaged version uses the very
same finite experiment and normalization as AbsoluteRare. -/

noncomputable section
open MeasureTheory Finset Filter MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Dictionary
open Transfer Layout Lags

variable {A K : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    [Nonempty A] [Fintype K] {p : Process A} (hp : p.Positive)
    {s : A → RatioMark K} (r : ClockRange s) (c : A → Space K)

def gainAmount (θ : K → Fin 3) (D : ℕ) {n m : ℕ} (pm : 0 < m) (u : Draws.Space n m) :=
  let a := Divide.layout u pm
  a.singleGain s c (a.laws hp) θ D (a.joint hp) (r.horizon (8*n*m))

def invoiced (θ : K → Fin 3) (b : Frames.Pace (Fintype.card K))
    {n m : ℕ} (pm : 0 < m) (u : Draws.Space n m) :=
  let a := Divide.layout u pm
  (a.frames s c).invoice (a.laws hp) b (a.joint hp) (r.horizon (8*n*m))
    (a.gain s c (a.laws hp) θ b.span)

theorem invoice_eq (θ : K → Fin 3) (b : Frames.Pace (Fintype.card K))
    {n m : ℕ} (pm : 0 < m) (u : Draws.Space n m) :
    invoiced hp r c θ b pm u = gainAmount hp r c θ b.span pm u := rfl

theorem divide_gain (norm : normalized s c) {D : ℕ} (pos : 0 < D)
    {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, ∀ pm : 0 < m, ∀ u : Draws.Space n m, ∀ θ : K → Fin 3,
      gainAmount hp r c θ D pm u ≤ (8*leading r p+ε)*(m*(n:ℝ)) := by
  filter_upwards [uniform_gain r c hp norm pos (show 0 < ε/8 by positivity)]
    with n bound m pm u θ
  have size : n ≤ 8*n*m :=
    le_trans (by omega : n ≤ 8*n) (Nat.le_mul_of_pos_right _ pm)
  refine (bound (Divide.layout u pm) size θ).trans_eq ?_
  push_cast
  ring

/-- A constant independent of D, before fixing the window span.
The only symbolic input is stationarity with positive spelling laws. -/
theorem actual_gain (contract : ∀ z, (s z).ratio < 1) (norm : normalized s c) :
    ∃ C : ℝ, 0 < C ∧ ∀ D : ℕ, 0 < D → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, ∀ pm : 0 < m, ∀ u : Draws.Space n m, ∀ θ : K → Fin 3,
        gainAmount hp (ClockRange.make s contract) c θ D pm u ≤ (C+ε)*(m*(n:ℝ)) :=
  ⟨8*leading (ClockRange.make s contract) p,mul_pos (by norm_num) (leading_pos _ _),
    fun _ pos _ ep => divide_gain hp _ c norm pos ep⟩

theorem gain_invoice (norm : normalized s c) {D : ℕ} (pos : 0 < D)
    {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, ∀ pm : 0 < m, ∀ u : Draws.Space n m, ∀ θ : K → Fin 3,
      ∀ b : Frames.Pace (Fintype.card K), b.span = D →
      invoiced hp r c θ b pm u ≤ (8*leading r p+ε)*(m*(n:ℝ)) := by
  filter_upwards [divide_gain hp r c norm pos ep] with n h m pm u θ b eq
  rw [invoice_eq,eq]
  exact h m pm u θ

theorem gain_average (norm : normalized s c) (b : Frames.Pace (Fintype.card K))
    {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ t l : ℕ, t*l = n → ∀ pn : 0 < t*l,
      ∀ m : ℕ, ∀ pm : 0 < m, ∀ θ : K → Fin 3,
      Average.mean (Draws.plan pn m) (invoiced hp r c θ b pm) ≤
        (8*leading r p+ε)*Series.volume t l m := by
  have pos : 0 < b.span := Nat.add_pos_left (Nat.mul_pos b.blocks b.step) _
  filter_upwards [gain_invoice hp r c norm pos ep] with n h t l e pn m pm θ
  subst n
  let q := Draws.plan pn m
  conv_rhs => rw [←Average.constant q ((8*leading r p+ε)*Series.volume t l m)]
  exact sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (h m pm u θ b rfl) (q.nn u)

end CutOverlaps.Dictionary
