import CutOverlaps.PastMarginal

/-! Every mesh observation of the infinite coded point is a
future observable. This allows the uniform marginal transfer
to be applied directly, without selecting directions at a
random stopping time. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.Past
open Transfer Cells Packet
open Filter StationaryCut
variable {A K : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] [Fintype K] (p : Process A)
    {s : A → RatioMark K} {c : A → Space K} (r : ClockRange s) (norm : Layout.normalized s c)


omit [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A] in
theorem code_splice (x y : Path A) :
    Natural.code r norm (splice 0 (x,y)) = Natural.code r norm y := by
  apply tendsto_nhds_unique (Natural.tends r norm _)
  apply (Natural.tends r norm y).congr
  intro n
  exact Natural.same_translation (after_splice 0 n x y).symm

theorem grid_future (k : ℕ) (u : Mode K) : futureOnly (actualGrid r norm k u) := by
  intro x y
  apply Cells.stable
  change (Natural.grid K).cell k (observed r norm u (splice 0 (x,y))) =
    (Natural.grid K).cell k (observed r norm u y)
  rw [observed,observed,code_splice r norm]

def lowerTail (α δ : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ b : ℝ, 0 < b → ∀ᶠ k : ℕ in atTop,
    ∀ u : Mode K, p.law.real (caught (actualGrid r norm k u)
      (stale p.law (α*k+2*δ*k - bonus k δ u - ε*k))) ≤ b

variable {α δ : ℝ}

theorem lowerTail.profile (ha : 0 ≤ α) (hd : 0 ≤ δ)
    (h : lowerTail p r norm α δ) : profile p r norm α δ := by
  intro ε pos
  let η := ε/(4+8*(α+2*δ))
  have hp : 0 < η := by unfold η; positivity
  obtain ⟨b,D,hb,_,transfer⟩ := marginal_transfer (ι := Mode K) p K hp
  obtain ⟨k₀,_,small⟩ := Frames.Pace.stretch |bits D| hp
  filter_upwards [h η hp b hb,eventually_ge_atTop k₀] with k good hk L hL
  let v (u : Mode K) := α*k+2*δ*k - bonus k δ u - η*k
  have nn : 0 ≤ α*k+2*δ*k := by positivity
  have bounds (u) : v u ≤ α*k+2*δ*k := by
    have z : 0 ≤ bonus k δ u := by unfold bonus; split <;> positivity
    exact (sub_le_self _ (by positivity)).trans (sub_le_self _ z)
  obtain ⟨e,it,en,avg,common⟩ := transfer (actualGrid r norm k) v _ nn bounds
    (grid_future r norm k) good L hL
  refine ⟨fun x => e x + η*k,it.add (integrable_const _),
    ae_of_all _ (fun x => add_nonneg (en _) (by positivity)),?_,fun u => ?_⟩
  · rw [integral_add it (integrable_const _),integral_const,probReal_univ,one_smul]
    have l := small.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) hp.le)
    have eq : (4+8*(α+2*δ))*η = ε :=
      mul_div_cancel₀ ε (show 0 < 4+8*(α+2*δ) by positivity).ne'
    linarith only [avg,l,congrArg (fun t : ℝ => t*k) eq,
      show 0 ≤ ε*k by positivity]
  filter_upwards [common u] with x hx
  unfold v at hx
  linarith only [hx]

end CutOverlaps.Dictionary.Past
