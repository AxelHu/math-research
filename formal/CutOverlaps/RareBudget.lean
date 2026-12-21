import CutOverlaps.WordTerminal

noncomputable section

/-! The absolute count has an explicit finite formula.
For each tested length the number of superblocks can
be taken arbitrarily large. -/

open MeasureTheory MobiusOverlaps.Cuts Finset Filter
open scoped Classical
namespace CutOverlaps.Dictionary
open Transfer Lags Layout

variable {A K : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    [Nonempty A] [Fintype K] {p : Process A} (hp : p.Positive)
    {s : A → RatioMark K} (r : ClockRange s) (c : A → Space K)

def absoluteCount (η : ℝ) {n m : ℕ} (pm : 0 < m) (u : Draws.Space n m) :=
  let a := Divide.layout u pm
  (a.frames s c).count (a.laws hp) (a.joint hp) η (r.horizon (8*n*m))

def AbsoluteRare :=
  ∀ b : ℕ, 0 < b → ∀ η : ℝ, 0 < η → η < 1 →
    ∀ k : ℕ, ∃ t : ℕ, k ≤ t ∧ ∃ pn : 0 < t*b, ∀ M : ℕ,
      ∃ m : ℕ, M ≤ m ∧ ∃ pm : 0 < m,
        Average.mean (Draws.plan pn m) (absoluteCount hp r c η pm) ≤ η*Series.volume t b m

def Natural.estimate (p : Process A) (s : A → RatioMark K) (c : A → Space K) (D : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, Natural.charge s c p n ≤ (D+ε)*n

theorem Natural.estimate.with_fee {p : Process A} {s : A → RatioMark K} {c : A → Space K}
    {D : ℝ} (h : Natural.estimate p s c D) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      Natural.fee K (Natural.width K) + Natural.charge s c p n ≤ (D+ε)*n := by
  have l := Signal.line (lt_add_of_pos_right (D+ε/2) (half_pos pos))
    (Natural.fee K (Natural.width K))
  filter_upwards [h _ (half_pos pos),l] with n hn ln
  linarith only [hn,ln]

end CutOverlaps.Dictionary

/-! Costs of the actual schedule, with just the
rare-level count and one scalar endpoint entropy as
the remaining bounds. -/

open MeasureTheory MobiusOverlaps.Cuts Finset
open scoped Classical
namespace CutOverlaps.Dictionary
open Transfer Lags Layout

variable {A K : Type*} [MeasurableSpace A] [Nonempty A] [Fintype K]
    {p : Process A} {f : A → AddMonoid.End (Space K)} {c : A → Space K}
    {τ : A → ℝ} {b t N m d : ℕ} {Ω : Type*} [Fintype Ω]
    {q : Schedule Ω N (t*b) m}

theorem Series.spent (a : Series p f c τ b t q) {r : ℝ}
    (h : ∀ u, ∀ i ∈ (a.trial u).tests,
      (a.trial u).frames.endCost (a.trial u).laws (a.trial u).joint i ≤ r*(t*b:ℕ)) :
    a.terminals ≤ r*Series.volume t b m := by
  apply Average.le
  intro u
  refine le_trans (sum_le_sum (s := (a.trial u).tests) (h u)) ?_
  rw [sum_const,(a.trial u).size,q.size,nsmul_eq_mul,Series.volume]
  exact le_of_eq (by ring)

variable [MeasurableSingletonClass A] [Fintype A] {s : A → RatioMark K}
    {hp : p.Positive} {r : ClockRange s} {D γ η ε : ℝ}

theorem Accurate.bounds (h : Accurate hp s c ε (t*b)) (norm : normalized s c)
    (pn : 0 < t*b) (pm : 0 < m) (hd : r.long (8*(t*b)*m) d) (sep : gap s c (t*b) d)
    (small : 8*ε ≤ η) (high : D+γ+2*ε ≤ actualRate p s c)
    (endCost : Natural.fee K (Natural.width K) +
      Natural.charge s c p (t*b) ≤ (D+ε)*(t*b:ℕ))
    (count : Average.mean (Draws.plan pn m) (absoluteCount hp r c η pm) ≤
      η*Series.volume t b m) :
    (canonical hp r norm pn pm hd sep).Bounds (capacity p r) γ η η := by
  let a := canonical hp r norm pn pm hd sep
  have nonneg := zero_le_one.trans (volume_one pn pm)
  have paid : a.terminals ≤ (D+ε)*Series.volume t b m := by
    apply Series.spent
    intro u i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    let x := Divide.layout u pm
    refine (x.single_end hp s c (x.pick j)).trans ?_
    rw [x.tested j hj]
    exact endCost
  obtain ⟨separate,excess,multipliers,earned⟩ := h.costs norm pn pm hd sep
  have e := mul_le_mul_of_nonneg_right small nonneg
  refine ⟨cap p r pn pm,separate,excess.trans e,multipliers.trans e,count,?_⟩
  change γ*Series.volume t b m ≤ a.margin
  rw [a.difference]
  linarith only [paid,earned,mul_le_mul_of_nonneg_right high nonneg]

end CutOverlaps.Dictionary
