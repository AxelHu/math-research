import CutOverlaps.HistorySetsCore

/-! Exact supremum derivative weights on the compact coded set.
Individual generators need not be Euclidean contractions. -/

noncomputable section
open Set Filter Topology RealMultipliers MobiusOverlaps.Cuts
open scoped Classical Pointwise
namespace CutOverlaps.History.Sets
open Components TestGeometry
variable {A : Type*} {f : A → ℂ → ℂ} {Ω K : Set ℂ} {o x y : ℂ} {n m : ℕ}
    {a b : Function.End Ω}


def slope (a : Function.End Ω) (x : ℂ) := ‖deriv (act a) x‖

def scale (K : Set ℂ) (a : Function.End Ω) := sSup (slope a '' K)

variable [Fintype A] {F : OpenFamily Ω f}

namespace Core
variable (c : Core F K)
include c

theorem continuous (ha : a ∈ level F n) : ContinuousOn (slope a) K :=
  (((hol F ha).deriv.continuousOn).mono c.sub).norm

theorem realizes (ha : a ∈ level F n) :
    ∃ z ∈ K, scale K a = slope a z ∧ ∀ y ∈ K, slope a y ≤ slope a z := by
  obtain ⟨z,hz,high⟩ := c.compact.exists_isMaxOn c.live (c.continuous ha)
  refine ⟨z,hz,?_,fun _ hy => high hy⟩
  apply IsGreatest.csSup_eq
  refine ⟨mem_image_of_mem _ hz,?_⟩
  rintro _ ⟨_,hy,rfl⟩
  exact high hy

theorem slope_le (ha : a ∈ level F n) (hx : x ∈ K) : slope a x ≤ scale K a := by
  obtain ⟨_,_,eq,high⟩ := c.realizes ha
  exact (high _ hx).trans_eq eq.symm

theorem scale_le (ha : a ∈ level F n) {B : ℝ} (high : ∀ z ∈ K, slope a z ≤ B) :
    scale K a ≤ B := by
  obtain ⟨z,hz,eq,_⟩ := c.realizes ha
  exact eq.trans_le (high z hz)

theorem positive (ha : a ∈ level F n) (hx : x ∈ K) : 0 < slope a x :=
  norm_pos_iff.mpr (regular F ha (c.sub hx))

theorem pos (ha : a ∈ level F n) : 0 < scale K a := by
  obtain ⟨x,hx⟩ := c.live
  exact (c.positive ha hx).trans_le (c.slope_le ha hx)

theorem unit : scale K (1 : Function.End Ω) = 1 := by
  obtain ⟨z,hz,eq,_⟩ := c.realizes (one_mem F)
  have h : act (1 : Function.End Ω) =ᶠ[𝓝 z] id :=
    mem_of_superset (F.op.mem_nhds (c.sub hz)) fun _ h => act_one h
  simp [eq,slope,h.deriv_eq]

theorem composition (ha : a ∈ level F m) (hb : b ∈ level F n) (hx : x ∈ K) :
    slope (a*b) x = slope a (act b x) * slope b x := by
  simp only [slope,chain F ha hb (c.sub hx),norm_mul]

theorem submult (ha : a ∈ level F m) (hb : b ∈ level F n) :
    scale K (a*b) ≤ scale K a * scale K b := by
  apply c.scale_le (show a*b ∈ level F (m+n) by
    rw [level_add]
    exact Finset.mul_mem_mul ha hb)
  intro z hz
  rw [c.composition ha hb hz]
  exact mul_le_mul (c.slope_le ha (c.maps hb hz)) (c.slope_le hb hz)
    (c.positive hb hz).le (c.pos ha).le

theorem prepend (ha : a ∈ level F m) (hb : b ∈ level F n) {r : ℝ}
    (low : ∀ z ∈ K, r ≤ slope a z) :
    r * scale K b ≤ scale K (a*b) := by
  obtain ⟨z,hz,eq,_⟩ := c.realizes hb
  have mem : a*b ∈ level F (m+n) := by rw [level_add]; exact Finset.mul_mem_mul ha hb
  refine le_trans ?_ (c.slope_le mem hz)
  rw [eq,c.composition ha hb hz]
  exact mul_le_mul_of_nonneg_right (low _ (c.maps hb hz)) (c.positive hb hz).le

end Core

end CutOverlaps.History.Sets
