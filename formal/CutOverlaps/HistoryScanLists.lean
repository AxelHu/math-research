import CutOverlaps.HistoryScanRecords

/-! Coordinate list estimates on translated grids, allowing
a scale shift that can exceed the absolute observation level. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components
variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}
    {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    {X Y Z : Type}

theorem jump {t x y : ℝ} {k v : ℕ} (h : |x-y| ≤ 2^k*period v) :
    digit v t x ≤ digit v t y + ↑(2^k:ℕ) := by
  have b : (digit v t x:ℝ) < digit v t y + ((2^k:ℕ):ℝ)+1 := by
    apply lt_of_mul_lt_mul_right _ (period_pos v).le
    push_cast
    linarith only [(abs_le.mp h).2,Phase.lower v t x,Phase.upper v t y]
  have i : digit v t x < digit v t y + ↑(2^k:ℕ)+1 := by exact_mod_cast b
  omega

theorem lists {O J : Type*} [MeasurableSpace O] [Fintype J]
    (g : Coding O J) (θ : ℝ) {P : Cells (Path O)} {v j k : ℕ}
    (h : g.precision P j (2^k*period v)) :
    Lists (Grid.moved (g.cell θ v) j) P (2^((k+2)*Fintype.card J)) := by
  intro x
  let z := g.label θ v (shift j x)
  let a (i : J) := z i - ↑(2^k:ℕ)
  let U (e : J → Fin (2^(k+2))) := {y : Path O | g.label θ v (shift j y) =
    fun i => a i + (e i).val}
  refine ⟨Finset.univ.image U,Finset.card_image_le.trans (by simp [pow_mul]),?_⟩
  intro y hy
  let w := g.label θ v (shift j y)
  have lo (i) : z i ≤ w i + ↑(2^k:ℕ) := jump (h x y hy i)
  have hi (i) : w i ≤ z i + ↑(2^k:ℕ) := jump (by rw [abs_sub_comm];exact h x y hy i)
  let e : J → Fin (2^(k+2)) := fun i => ⟨(w i-a i).toNat,by
    have t := hi i
    have b : 0 < (2:ℕ)^k := by positivity
    unfold a
    rw [pow_add]
    change _ < 2^k * 4
    omega⟩
  have eq : w = fun i => a i + (e i).val := by
    funext i
    have t := lo i
    dsimp only [a,e]
    omega
  refine Finset.mem_image.mpr ⟨e,Finset.mem_univ _,?_⟩
  change {u : Path O | g.label θ v (shift j u) = _} =
    {u : Path O | g.label θ v (shift j u) = w}
  rw [eq]

end CutOverlaps.History.Sets.Scan
