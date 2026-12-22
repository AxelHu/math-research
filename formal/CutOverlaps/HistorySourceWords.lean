import CutOverlaps.HistoryComplexGrouping
import MobiusOverlaps.Blocking
import CutOverlaps.OriginalLabels

/-! The block action evaluated on the actual grouped process is the
original prefix, at the level of functions. A monoid of maps of the
original domain gives an entropy rate at all lengths. -/
noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History
open Components TestGeometry

variable {A : Type*} {φ : A → ℂ → ℂ} {Δ K : Set ℂ} {L : ℕ}

theorem grouped_letter (n L : ℕ) (x : Path A) :
    groupWords L x n = block 0 L (shift ((n*L : ℕ) : ℤ) x) := by
  funext i
  simp [groupWords,block,shift,add_comm]

theorem grouped_composition [Nonempty A] (φ : A → ℂ → ℂ) (n L : ℕ) (x : Path A) :
    composeMaps (product φ) n (groupWords L x) = composeMaps φ (n*L) x := by
  induction n with
  | zero => simp [composeMaps]
  | succ n ih =>
    rw [composeMaps,ih,grouped_letter,read_product,Nat.succ_mul,compose_add]

def domainLetter (family : RealMultipliers.OpenFamily Δ φ) (i : A) : Function.End Δ :=
  fun x => ⟨φ i x,(family.letter i).maps x.property⟩

theorem domain_word (family : RealMultipliers.OpenFamily Δ φ) (n : ℕ) (w : Path A) (x : Δ) :
    (multiply (domainLetter family) n w x : ℂ) = composeMaps φ n w x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => exact ih (domainLetter family (w n) x)

theorem domain_same (family : RealMultipliers.OpenFamily Δ φ) (n : ℕ) (v w : Path A) :
    multiply (domainLetter family) n v = multiply (domainLetter family) n w ↔
      EqOn (composeMaps φ n v) (composeMaps φ n w) Δ := by
  constructor
  · intro eq x hx
    exact (domain_word family n v ⟨x,hx⟩).symm.trans
      ((congrArg (fun f : Function.End Δ => (f ⟨x,hx⟩ : ℂ)) eq).trans
        (domain_word family n w ⟨x,hx⟩))
  intro eq
  funext x
  exact Subtype.ext ((domain_word family n v x).trans
    ((eq x.property).trans (domain_word family n w x).symm))

theorem domain_core (family : RealMultipliers.OpenFamily Δ φ)
    (sub : K ⊆ Δ) (inside : (interior K).Nonempty) (n : ℕ) (v w : Path A) :
    EqOn (composeMaps φ n v) (composeMaps φ n w) K ↔
      EqOn (composeMaps φ n v) (composeMaps φ n w) Δ := by
  refine ⟨?_,fun eq => eq.mono sub⟩
  intro eq
  have hol (x : Path A) : AnalyticOnNhd ℂ (composeMaps φ n x) Δ := by
    rw [composed_word]
    exact family.hol _
  obtain ⟨z,hz⟩ := inside
  apply (hol v).eqOn_of_preconnected_of_eventuallyEq (hol w) family.conn.isPreconnected
    (sub (interior_subset hz))
  exact mem_of_superset (mem_interior_iff_mem_nhds.mp hz) (fun _ h => eq h)

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]

theorem original_eq (φ : A → ℂ → ℂ) (Δ : Set ℂ) (n : ℕ) (w v : Path A) :
    v ∈ (originalLabel φ Δ n).atPoint w ↔ EqOn (composeMaps φ n v) (composeMaps φ n w) Δ := by
  change ((fun z : Δ => composeMaps φ n (extend (block 0 n v)) z) =
    fun z : Δ => composeMaps φ n (extend (block 0 n w)) z) ↔ _
  rw [maps_agree φ n (read_extend _),maps_agree φ n (read_extend _)]
  exact ⟨fun eq x hx => congrFun eq ⟨x,hx⟩,fun eq => funext fun z => eq z.property⟩

theorem domain_rate (family : RealMultipliers.OpenFamily Δ φ) (p : Process A) :
    Tendsto (fun n : ℕ => entropyOf p (originalLabel φ Δ n) / (n:ℝ)) atTop
      (𝓝 (rateOf (domainLetter family) p)) := by
  have label : originalLabel φ Δ = productLabel (domainLetter family) := by
    funext n
    apply Cells.ext
    intro w
    ext v
    rw [original_eq,product_eq,domain_same family]
  rw [label]
  exact rate_limit _ _

end CutOverlaps.History
