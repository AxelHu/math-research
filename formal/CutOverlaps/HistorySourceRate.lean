import CutOverlaps.HistorySourceWords
import CutOverlaps.Realized
import CutOverlaps.CellProjection

/-! Grouping multiplies the true entropy rate of equality of maps
by the block length. The equality is on the original open domain
and holds at every positive length divisible by the block length. -/
noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History
open Components TestGeometry

variable {A : Type*} {φ : A → ℂ → ℂ} {Δ K : Set ℂ} {L : ℕ}

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    {D : Type*} (r : Realized (product φ : Word A L → ℂ → ℂ) K D)

theorem grouped_label (family : RealMultipliers.OpenFamily Δ φ)
    (sub : K ⊆ Δ) (inside : (interior K).Nonempty) (n : ℕ) :
    (productLabel r.system.inner n).read (group_measurable L) = originalLabel φ Δ (n*L) := by
  apply Cells.ext
  intro w
  ext v
  change groupWords L v ∈ (productLabel r.system.inner n).atPoint (groupWords L w) ↔ _
  rw [product_eq,r.same,grouped_composition,grouped_composition,domain_core family sub inside,
    original_eq]

theorem grouped_entropy (family : RealMultipliers.OpenFamily Δ φ)
    (sub : K ⊆ Δ) (inside : (interior K).Nonempty) (p : Process A) (n : ℕ) :
    entropyOf (p.blocked L) (productLabel r.system.inner n) =
      entropyOf p (originalLabel φ Δ (n*L)) := by
  have law := Cells.read_entropy (group_measurable L) p.law
    (productLabel r.system.inner n) (Cells.trivialCells _)
  rw [grouped_label r family sub inside] at law
  exact law.symm

theorem grouped_rate (family : RealMultipliers.OpenFamily Δ φ)
    (sub : K ⊆ Δ) (inside : (interior K).Nonempty) (pos : 0 < L) (p : Process A) :
    rateOf r.system.inner (p.blocked L) = L * rateOf (domainLetter family) p := by
  have far : Tendsto (fun n : ℕ => n*L) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_right n pos) tendsto_id
  apply tendsto_nhds_unique (rate_limit r.system.inner (p.blocked L))
  apply (((domain_rate family p).comp far).const_mul (L:ℝ)).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply,grouped_entropy r family sub inside,Nat.cast_mul]
  field_simp

end CutOverlaps.History
