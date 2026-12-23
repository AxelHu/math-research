import CutOverlaps.HistoryScanAddress

/-! Two-way comparison of the point cell with the center cell
at exactly the same resolution v. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components
variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}
    {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    {X Y Z : Type}

variable {q : Pack A} [Fintype A] (p : Normal F K D I V i r)
    {a b u v : ℕ} {T : Set (Path q.R)} (B : Band q φ I l a b T)
include p B

theorem Band.center_cost {J d : ℕ} (cap : ∀ x y, x ∈ I → y ∈ I → dist x y ≤ (2:ℝ)^J)
    (eq : v = a+d) :
    entropy q.paths univ (address q φ l v) (q.location p v) ≤
      ((J:ℝ)+d+4)*2 + (1+q.paths.real Tᶜ*((J:ℝ)+v+2)*2) := by
  let P := q.location p v
  let Q := P.pair (address q φ l v)
  have read : Clock.Inspect P Q (fun x => plane (center q φ l x)) v :=
    fun x y => and_congr_right fun _ => address_at q φ l v x y
  have origin := interior_subset p.room
  refine (Shared.monotone q.paths (show Q.refines (address q φ l v) from snd _ _) P).trans ?_
  have all (x y : Path q.R) (_ : y ∈ P.atPoint x) (j : Fin 2) :
      |plane (center q φ l x) j-plane (center q φ l y) j| ≤ 2^(J+v)*period v := by
    rw [pow_add,mul_assoc,Clock.shift_period le_rfl,Nat.sub_self]
    have cost := cap _ _ (row_keeps q p x l origin) (row_keeps q p y l origin)
    simpa only [period,tolerance_nat,pow_zero,mul_one] using
      (plane_dist (center q φ l x) (center q φ l y) j).trans cost
  have good (x : Path q.R) (hx : x ∈ T) (y : Path q.R) (hy : y ∈ T)
      (same : y ∈ P.atPoint x) (j : Fin 2) :
      |plane (center q φ l x) j-plane (center q φ l y) j| ≤ 2^(J+d+2)*period v := by
    have dist' := extra ((dist_comm _ _).trans_le (B.closed p cap eq _ hx origin))
      ((dist_comm _ _).trans_le (B.closed p cap eq _ hy origin)) (q.size p same)
    exact (plane_dist _ _ j).trans dist'
  refine (vector_fee q.paths read B.meas all good).trans_eq ?_
  push_cast
  ring

omit B p [Fintype A] in
theorem prefix_price (k m : ℕ) :
    entropy q.paths univ (Grid.moved (CutOverlaps.words q.R m) k) (blank _) =
      m * Dictionary.price q.ν id :=
  Clock.prefix_price (records q) k m

end CutOverlaps.History.Sets.Scan
