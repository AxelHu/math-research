import CutOverlaps.PastBranches

/-! One fixed block length and rate budget per chart of directions.
The criterion contains neither a conditional law nor any asymptotic
statement about projected meshes. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter
open scoped Classical
namespace CutOverlaps.Dictionary.Past
open Transfer Packet Components
variable {A K : Type*} [Fintype K] [Fintype A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A] (p : Process A)
    {s : A → RatioMark K} {c : A → Space K}
    (r : ClockRange s) (norm : Layout.normalized s c)

structure Chart (A : Type*) where
  a : ℕ
  d : ℕ
  L : ℕ
  letters : 0 < a
  ticks : 0 < L
  price : Word A a → ℝ
  nonneg : ∀ w, 0 ≤ price w

def viable (s : A → RatioMark K) (w : ℝ) (f : Chart A) :=
  f.a * Natural.chi p s < f.L ∧
  w*f.L + averagePrice f.price p ≤ f.a*Information.sourceRate p

variable {w : ℝ}

theorem chart_bound (f : Chart A) (ok : viable p s w f) {t : ℝ}
    (nn : 0 ≤ t) (below : t < w) {η : ℝ} (pos : 0 < η) :
    ∀ᶠ k : ℕ in atTop, ∀ u : Space K, ‖u‖ = 1 → permits s c f.d f.price u →
      p.law.real {x | bits (p.law.real (projectedCell r norm k u x)) < t*k} ≤ η := by
  obtain ⟨b,cheap⟩ := (Ball.periods_zero.eventually_lt_const (half_pos pos)).exists
  have gain : t*f.L+averagePrice f.price p < f.a*Information.sourceRate p :=
    (add_lt_add_left (mul_lt_mul_of_pos_right below
      (Nat.cast_pos.mpr f.ticks)) _).trans_le ok.2
  have h := typically_funded f.price p r f.letters f.nonneg f.ticks ok.1 nn gain f.d b
  have lim := rare_events p.law
    (B := fun k => (funded f.price p s f.L f.d t b k)ᶜ)
    (fun k => (funded_meas _ _ _ _ _ _ _ k).compl)
    (h.mono fun _ hx => hx.mono fun _ h' => not_not.mpr h')
  filter_upwards [lim.eventually_lt_const (half_pos pos)] with k good u hu permit
  apply (word_tail r norm p hu permit k f.L t b).trans
  exact (add_le_add good.le cheap.le).trans_eq (add_halves η)

variable {I : Type*} [Finite I] (F : I → Chart A)

theorem chart_tail (ok : ∀ i, viable p s w (F i))
    (cover : ∀ u : Space K, ‖u‖ = 1 → ∃ i, permits s c (F i).d (F i).price u) :
    projectedTail p r norm w := by
  intro t lt b pos
  rcases le_total 0 t with nonneg|negative
  · have many := (eventually_all).mpr fun i =>
      chart_bound p r norm (F i) (ok i) nonneg lt pos
    filter_upwards [many] with k good u hu
    obtain ⟨i,permit⟩ := cover u hu
    exact good i u hu permit
  filter_upwards with k u _
  have z : t*k ≤ 0 := mul_nonpos_of_nonpos_of_nonneg negative (Nat.cast_nonneg k)
  have empty : {x | bits (p.law.real (projectedCell r norm k u x)) < t*k} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun x => not_lt.mpr
      (z.trans (bits_nonneg measureReal_nonneg
        ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)))
  rw [empty,measureReal_empty]
  exact pos.le

end CutOverlaps.Dictionary.Past
