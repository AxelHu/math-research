import CutOverlaps.PairCurveVariation
import CutOverlaps.PairCurveBlocks
import CutOverlaps.HistoryComplexStrict
import CutOverlaps.PlaneSystem

/-! Build the ambient realization and a compact invariant set
of coded points on the real axis. The latter is allowed to have
many components. Angular sampling is automatic for every
positive process after blocking. -/

noncomputable section
open Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Curve.Model
open TestGeometry Components Geometric Angles

variable {A : Type*} [Nonempty A] {Ω K : Set ℂ} {f : A → ℂ → ℂ}
    (m : Model Ω f)

omit [Nonempty A] in
theorem compact_locus (compact : IsCompact K) (inside : K ⊆ Ω) :
    IsCompact (K ∩ m.locus) := by
  have eq : K ∩ m.locus = K ∩ (Ω \ m.locus)ᶜ := by
    ext z
    change (z ∈ K ∧ z ∈ m.locus) ↔ (z ∈ K ∧ ¬(z ∈ Ω ∧ z ∉ m.locus))
    exact ⟨fun h => ⟨h.1,fun g => g.2 h.2⟩,
      fun h => ⟨h.1,Classical.byContradiction (fun g => h.2 ⟨inside h.1,g⟩)⟩⟩
  rw [eq]
  exact compact.inter_right m.closed.isClosed_compl

variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

theorem realize (compact : IsCompact K) (inside : K ⊆ Ω) (zeroK : 0 ∈ K)
    (stay : ∀ i, MapsTo (f i) K (interior K))
    (strict : ∀ i, ∀ x ∈ K, ∀ y ∈ K, x ≠ y → dist (f i x) (f i y) < dist x y)
    (small : ∀ i, ∀ x ∈ K, ‖deriv (f i) x‖ < 1) :
    ∃ r : Realized f K Unit, r.core = K ∧ r.outer ⊆ Ω ∧
      (∀ w, (r.observation.point w).val ∈ m.locus) ∧
      ∀ p : Process A, p.Positive → FiniteAngles p r.observation (modulus ℂ) := by
  let Z := K ∩ m.locus
  have origin : (0:ℂ) ∈ Z := ⟨zeroK,m.zero⟩
  have inv (i : A) : MapsTo (f i) Z Z :=
    fun _ hx => ⟨interior_subset (stay i hx.1),m.stable i hx.2⟩
  have sub : Z ⊆ K := inter_subset_left
  have closed : IsCompact Z := m.compact_locus compact inside
  obtain ⟨r,core,outer,coded⟩ := Realized.axis compact m.family.op inside stay strict small
    (fun i => (m.family.letter i).inj) (fun i => (m.family.letter i).hol.differentiableOn)
    closed.isClosed ⟨_,origin⟩ sub inv (fun x hx => m.real x hx.2)
  obtain ⟨d⟩ := Distortion.analytic r.system closed (sub.trans (r.contains.trans r.system.sub))
    inv (fun i => (m.family.letter i).hol.mono (sub.trans inside))
    (fun i x hx => small i x hx.1)
  exact ⟨r,core,outer,fun w => (coded w).2,m.finite_angles d origin inter_subset_right r coded⟩

theorem blocks :
    ∃ K, IsCompact K ∧ IsConnected K ∧ K ⊆ Ω ∧
      (∀ i, closure (f i '' Ω) ⊆ interior K) ∧
      ∀ᶠ L : ℕ in atTop, 0 < L ∧
        ∃ r : Realized (product f : Word A L → ℂ → ℂ) K Unit,
          r.core = K ∧ r.outer ⊆ Ω ∧
          (∀ w, (r.observation.point w).val ∈ m.locus) ∧
          ∀ p : Process (Word A L), p.Positive → FiniteAngles p r.observation (modulus ℂ) := by
  obtain ⟨K,compact,conn,sub,hull,contract⟩ := History.contracting_blocks m.family
  have zeroK : (0:ℂ) ∈ K := interior_subset (hull m.ref (subset_closure ⟨0,m.center,m.fixes⟩))
  refine ⟨K,compact,conn,sub,hull,?_⟩
  filter_upwards [eventually_gt_atTop 0,contract] with L pos good
  exact ⟨pos,(m.blocked pos).realize compact sub zeroK
    (fun i => (good i).1) (fun i => (good i).2.1) (fun i => (good i).2.2)⟩

end CutOverlaps.Curve.Model