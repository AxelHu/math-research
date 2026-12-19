import MultiplicativeConvolutions.RootClockCylinders
import MultiplicativeConvolutions.FirstGoodCylinders

/-! Partition the original heterogeneous addresses entering an open
family into their *first* stopped product cylinders wholly in one family
member. No assumption about a common positive distance to the union
boundary or a fixed level of first entry is used. -/
noncomputable section
namespace MultiplicativeConvolutions.OriginalLocalCylinderPartition
open Set MeasureTheory Filter
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.RootClockCylinders
open MultiplicativeConvolutions.FirstGoodCylinders
open scoped Classical
variable {I J : Type*} [Fintype I] {m : I→ℕ} {E : I→Set ℝ}
  (C : ∀ i,CodingData (E i) (m i)) (s : ∀ i,Fin (m i)→ℝ) {a : ℝ} (ha : 0<a)
  (hA : ∀ i j,a≤clockDuration (s i) j) (U : J→Set (I→ℝ))

def point (x : Path m) (i : I) := (C i).code (x i)

def whole (n : ℕ) (l : Key m) := ∃ j,∀ x : Path m,key s ha hA n x=l→point C x∈U j

include ha hA in
theorem covered_original {W : ℝ} (hW₀ : 0<W) (hW : ∀ i j,clockDuration (s i) j≤W)
    (hU : ∀ j,IsOpen (U j)) :
    region (fun n : ℕ=>key s ha hA n) (whole C s ha hA U)=point C ⁻¹' ⋃ j,U j := by
  ext x
  constructor
  · rintro ⟨n,j,h⟩;exact Set.mem_iUnion.mpr ⟨j,h x rfl⟩
  · intro hx
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hx
    obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp (hU j) (point C x) hj
    obtain ⟨n,hn⟩ := (shrink_at_integer_times s ha hA C hW₀ hW hε).exists
    refine ⟨n,j,fun y hy=>hball ?_⟩
    exact hn y x hy

theorem original_partition {W : ℝ} (hW₀ : 0<W) (hW : ∀ i j,clockDuration (s i) j≤W)
    (hU : ∀ j,IsOpen (U j)) (Q : Measure (Path m)) :
    let k := fun n : ℕ=>key s ha hA n
    let g := whole C s ha hA U
    (⋃ t : Tag k g,piece k g t)=point C ⁻¹' ⋃ j,U j ∧
      Pairwise (fun t u=>Disjoint (piece k g t) (piece k g u)) ∧
      (∀ t : Tag k g,MeasurableSet (piece k g t) ∧ ∃ j,∀ x∈piece k g t,point C x∈U j) ∧
      Q.restrict (point C ⁻¹' ⋃ j,U j)=Measure.sum (fun t : Tag k g=>Q.restrict (piece k g t)) := by
  intro k g
  have href (n k' : ℕ) (hn : n≤k') (x y : Path m) : k k' x=k k' y→k n x=k n y :=
    nested_key s ha hA (Nat.cast_le.mpr hn)
  have hm (n : ℕ) : Measurable (k n) := measurable_key s ha hA n
  have he := covered_original C s ha hA U hW₀ hW hU
  obtain ⟨hfull,hdis⟩ := partition k g href
  exact ⟨hfull.trans he,hdis,fun t=>⟨measurable_piece k g hm t,t.property.2.1⟩,
    he ▸ restricted_sum k g hm href Q⟩
end MultiplicativeConvolutions.OriginalLocalCylinderPartition
