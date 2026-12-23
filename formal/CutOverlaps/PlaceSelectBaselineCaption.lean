import CutOverlaps.PlaceSelectBaselineExpense
import CutOverlaps.HistoryScanRecords
import CutOverlaps.PacketGainBaseLabel

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Shield
open DistinctPressure DistinctPressure.PacketGain Cells

variable {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    [Fintype A] (p : Normal F K D I V i r)


variable {M : ℕ} {W : Plan φ I M} (Q : Slotted W.S) (a : Target φ I M n ↥(level F n))

namespace Box
variable (B : Box A)
  [Nonempty ↥(level F n)] [MeasurableSpace ↥(level F n)] [MeasurableSingletonClass ↥(level F n)]
  (κ : Measure ↥(level F n)) [IsProbabilityMeasure κ] {t u v : ℕ}

local notation "run" => RealMultipliers.word φ
local notation "T" => B.draw a Q κ m
local notation "E₀" => B.outside (m := m) a Q κ
local notation "V₀" => B.copies (m := m) a Q κ
local notation "X₀" => B.target (m := m) a Q κ
local notation "new₀" => symbol E₀


def caption (m t : ℕ) :=
  tripleLabel (a.tag t ∘ B.target (m := m) a Q κ) (B.outside (m := m) a Q κ)
    (Q.q.oldTag p B.last t ∘ B.copies (m := m) a Q κ)

theorem exposed (t : ℕ) :
    symbol (B.caption p Q a κ m t) =
      PacketGain.base (symbol (a.tag t ∘ X₀)) new₀ (symbol (Q.q.oldTag p B.last t ∘ V₀)) :=
  symbol_triple _ _ _

theorem diameter (live : 1 ≤ M) (x y : (T).R)
    (same : B.caption p Q a κ m t x = B.caption p Q a κ m t y) {z : ℂ} (hz : z ∈ I) :
    dist ((T).map φ x z) ((T).map φ y z) ≤ 2 * period t := by
  rcases x with ⟨⟨e,v⟩,x⟩
  rcases y with ⟨⟨f,w⟩,y⟩
  change (a.tag t x,e,Q.q.oldTag p B.last t v) = (a.tag t y,f,Q.q.oldTag p B.last t w) at same
  simp only [Prod.mk.injEq] at same
  obtain ⟨one,equal,three⟩ := same
  subst f
  let h := run (Q.q.row v ++ B.last) z
  let j := run (Q.q.row w ++ B.last) z
  have hh : h ∈ I := Layout.keep p _ hz
  have hj : j ∈ I := Layout.keep p _ hz
  have gap : dist h j ≤ period t := Q.q.old_near p B.last three hz
  let b := B.bridge e
  have hb := Layout.keep p b hh
  have hj' := Layout.keep p b hj
  have low := (Layout.weak p (a.word y) hb hj').trans ((Layout.weak p b hh hj).trans gap)
  change dist (run (B.spell a Q e v x) z) (run (B.spell a Q e w y) z) ≤ _
  have bound : dist (run (B.outer e) (run (a.word x) (run b h)))
      (run (B.outer e) (run (a.word y) (run b j))) ≤ 2 * period t := by
    refine (Layout.weak p (B.outer e) (Layout.keep p (a.word x) hb)
      (Layout.keep p (a.word y) hj')).trans ?_
    rw [two_mul]
    exact (dist_triangle _ (run (a.word y) (run b h)) _).trans
      (add_le_add (a.near live one _ hb) low)
  simpa only [spell,b,h,j,app] using bound

end Box
end Shield

end CutOverlaps.History.Sets
