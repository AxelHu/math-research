import CutOverlaps.PlaceSelectLocateCharts

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Locate
open DistinctPressure DistinctPressure.PacketGain Localization

variable {x y z u : ℂ} {R h C a t r : ℝ} {j b v e : ℕ} {f : ℂ → ℂ}

variable {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {q : ℂ}
    [Fintype A] (d : Disks.Ground F K D I V i q)
    {U W H : List A}

local notation "run" => RealMultipliers.word φ

namespace Atlas
variable (c : Atlas I V)

/-- A single union of exceptional points works for all continuation words. -/
theorem localize (hf : Zeros.Bounded V f ((2:ℝ)^c.b))
    (small : period v ≤ period c.J/2) (hk : 0 < k)
    (far : ∃ z ∈ I, period k < ‖f z‖) :
    ∃ Z : Finset ℂ, Z.card ≤ c.centers.card * (c.K*k) ∧
      ∀ x ∈ I, Locate.Outside Z v x → Trace f x v (c.K*k) := by
  have pr := period_pos c.J
  have large : (1:ℝ) < 2^c.b := one_lt_pow₀ (by norm_num) c.positive.ne'
  have disk (y : ℂ) (hy : y ∈ c.centers) :
      Localization.Bounded f y (period c.J) ((2:ℝ)^c.b) :=
    ⟨hf.smooth.mono (c.room y hy),fun z hz => hf.bound _ (c.room y hy hz)⟩
  have pick (y : ℂ) : ∃ Z, y ∈ c.centers →
      Local f y (period c.J) ((2:ℝ)^c.b) (period v) (c.K*k) Z := by
    by_cases hy : y ∈ c.centers
    · obtain ⟨w,near,hit⟩ := c.pass y hy f hf k hk far
      obtain ⟨Z,good⟩ := (disk y hy).localize pr hf.pos (period_pos v)
        (by linarith) near hit
      exact ⟨Z,fun _ => good⟩
    exact ⟨∅,fun mem => (hy mem).elim⟩
  choose Z good using pick
  refine ⟨c.centers.biUnion Z,Finset.card_biUnion_le.trans ((Finset.sum_le_sum
    (fun y hy => (good y hy).size)).trans_eq (by simp)),?_⟩
  intro x hx out
  obtain ⟨y,hy,near⟩ := c.dense x hx
  exact trace pr c.unit small large (disk y hy) near
    (fun _ hz => out _ (Finset.mem_biUnion.mpr ⟨y,hy,hz⟩)) (good y hy)

include d in
theorem difference (U W : List A) :
    Zeros.Bounded V (fun z => run U z - run W z) ((2:ℝ)^c.b) := by
  refine ⟨by positivity,((F.hol U).differentiableOn.sub
    (F.hol W).differentiableOn).mono d.base.inside,?_⟩
  intro z hz
  rw [←dist_eq_norm]
  exact (dist_le_diam_of_mem d.base.sys.compact.isBounded
    (d.wide U hz) (d.wide W hz)).trans c.diameter

end Atlas
end Locate

end CutOverlaps.History.Sets
