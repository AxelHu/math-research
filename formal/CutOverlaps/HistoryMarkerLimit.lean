import CutOverlaps.HistoryMarkerMean

/-! A harmonic intersection functional from finite pullback words.
Stationarity is the vanishing boundary term of the Cesàro sum. -/

noncomputable section
open Set Filter Topology Module DistinctPressure
open scoped Classical
namespace CutOverlaps.History.Markers

variable {ι K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable (T : ι → V →ₗ[K] V) [Fintype ι] (p : ι → ℝ)
    (hp : ∀ i, 0 < p i) (mass : ∑ i, p i = 1)

theorem bottom (W : Submodule K V) (n : ℕ) : term T p n W ⊥ = 0 := by
  induction n generalizing W with
  | zero => exact intersectionRank_bot _
  | succ n ih => simp [term,ih]

include hp mass in
theorem avoid_limit (ht : ∀ i, Function.Injective (T i)) (hf : NoFiniteInvariant T)
    {W : Submodule K V} (finite : FiniteDimensional K W) :
    ∃ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop ∧
      ∀ E : Submodule K V, FiniteDimensional K E →
        Tendsto (mean (fun j => term T p j W E)) U (𝓝 0) := by
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have top : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  let a (E : Submodule K V) (n : ℕ) := term T p n W E
  have bd (E) : ∀ n, a E n ∈ Icc 0 (finrank K W : ℝ) := bounds T p hp mass ht finite E
  choose g range_g tend using fun E => mean_limit U top (bd E)
  have zero : g ⊥ = 0 := by
    apply tendsto_nhds_unique (tend ⊥)
    refine (show Tendsto (fun _ : ℕ => (0 : ℝ)) U (𝓝 0) from
      tendsto_const_nhds).congr' (Eventually.of_forall ?_)
    intro n
    simp [mean,a,bottom]
  have mod (E F : Submodule K V) : g E + g F ≤ g (E ⊓ F) + g (E ⊔ F) := by
    refine le_of_tendsto_of_tendsto ((tend E).add (tend F))
      ((tend _).add (tend _)) (Eventually.of_forall ?_)
    intro n
    dsimp only
    rw [←mean_add,←mean_add]
    exact mean_mono (supermodular T p hp finite E F) n
  have stationary (E : Submodule K V) : g E = ∑ i, p i * g (E.comap (T i)) := by
    have l := ((mean_shift (bd E)).mono_left top).add (tend E)
    simp only [sub_add_cancel,zero_add] at l
    have rhs := tendsto_finset_sum Finset.univ (fun i _ =>
      (tend (E.comap (T i))).const_mul (p i))
    refine tendsto_nhds_unique l (rhs.congr' (Eventually.of_forall ?_))
    intro n
    dsimp only
    rw [←mean_sum p (fun i => a (E.comap (T i)))]
    exact congrArg (fun f => mean f n) (funext fun j => (shift T p ht W E j).symm)
  refine ⟨U,top,?_⟩
  intro E finiteE
  have le := stationary_supermodular_nonpos T ht hf p hp mass g (finrank K W)
    zero (fun H _ => (range_g H).2) (fun H F _ _ => mod H F)
    (fun H _ => stationary H) E finiteE
  rw [←le.antisymm (range_g E).1]
  exact tend E

end CutOverlaps.History.Markers
