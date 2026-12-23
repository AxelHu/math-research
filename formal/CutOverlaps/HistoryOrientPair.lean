import CutOverlaps.HistoryOrientCut
import CutOverlaps.HistoryPlaneScale

/-! The bounded analytic derivative reading for every finite outer word. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory
open scoped Classical
namespace CutOverlaps.History.Oriented
open Cells Phase Components GroupGain Sets

variable {A : Type*} [Fintype A] {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {D : ℝ} {i : A} {r : ℂ}
  {F : RealMultipliers.OpenFamily Ω φ} {g : Disks.Ground F K D I V i r}
  {L : Bool → List A} {T : ℕ → Bool → List A} {q : Pack A} {J N m : ℕ}

open RealMultipliers (word_append)
local notation "W" => RealMultipliers.word φ
variable {z w : ℂ} {x y a h ε : ℝ}

structure LogPair (φ : A → ℂ → ℂ) (V : Set ℂ) (L : Bool → List A) where
  G : List A → ℂ → ℂ
  C : ℝ
  lo : ℝ
  hi : ℝ
  pos : 0 < lo
  big : 0 < hi
  bound : ∀ U, ∀ z ∈ V, ‖G U z‖ ≤ C
  analytic : ∀ U, AnalyticOnNhd ℂ (G U) V
  metric : ∀ U, ∀ z ∈ V, ∀ w ∈ V,
    lo * dist z w ≤ dist (G U z) (G U w) ∧
    dist (G U z) (G U w) ≤ hi * dist z w
  exp : ∀ U, ∀ z ∈ V, Complex.exp (G U z) =
    deriv (RealMultipliers.word φ (U ++ L false)) z / deriv (RealMultipliers.word φ (U ++ L true)) z

theorem readings (g : Disks.Ground F K D I V i r) :
    ∃ L : Bool → List A, Nonempty (LogPair φ V L) := by
  letI : Nonempty A := ⟨i⟩
  have live : V.Nonempty := ⟨0,g.center⟩
  obtain ⟨c⟩ := Plane.reference F g.data g.base.inside live i
  obtain ⟨l,P,q,read,k,U,b,nz,rel⟩ := c.choose g.base.nonlinear
    (by norm_num : (0:ℝ) < 1/2)
  obtain ⟨lo,hi,pl,ph,metric⟩ := rel.metric g.data (by norm_num) (by norm_num) nz live
  obtain ⟨C,bound⟩ := read.bounded
  refine ⟨fun b => List.ofFn (P b),⟨⟨fun u => q.signal u.get,C,lo,hi,pl,ph,
    fun u => bound u.get,fun u => read.analytic u.get,fun u => metric u.get,?_⟩⟩⟩
  intro u z hz
  have eq := read.exp u.get z hz
  simp only [TestGeometry.product_append,product_word,List.ofFn_get,word_append] at eq ⊢
  exact eq

end CutOverlaps.History.Oriented
