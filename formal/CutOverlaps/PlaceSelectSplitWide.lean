import CutOverlaps.PlaceSelectSplitRare
import CutOverlaps.PlaceSelectSplitUpper
import CutOverlaps.PlaceSelectSplitBatch

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Split
open Cells DistinctPressure DistinctPressure.PacketGain
variable {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    [Fintype A] {d : Disks.Ground F K D I V i r}
    {a b c δ e t : ℝ} {x y : ℂ}

local notation "run" => RealMultipliers.word φ

variable {s : ℕ} {T R : Test A}

open Angles
variable (d₀ : Disks.Ground F K D I V i r)
def band := ⌈2*d₀.C*d₀.data.maximum⌉₊
def price := bits (1/(((2*band d₀ + 1)^2:ℕ):ℝ))

theorem wide : 2*d₀.data.maximum ≤ band d₀ ∧ 2*d₀.C ≤ band d₀ := by
  have bound := Nat.le_ceil (2*d₀.C*d₀.data.maximum)
  have h := d₀.one
  have l := d₀.data.large
  exact ⟨(by nlinarith : 2*d₀.data.maximum ≤ 2*d₀.C*d₀.data.maximum).trans bound,
    (by nlinarith : 2*d₀.C ≤ 2*d₀.C*d₀.data.maximum).trans bound⟩

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {X : Cells Y} {z : Y → K}

theorem wide_bill [IsProbabilityMeasure μ] (me : Measurable z)
    (near : ∀ x y, y ∈ X.atPoint x → dist (z x:ℂ) (z y) ≤ band d₀*period n) :
    entropy μ univ ((bins K n).read me) X ≤ price d₀ := by
  let B := band d₀
  let region (x : ℝ) := Finset.Icc (digit n 0 x - B) (digit n 0 x + B)
  have num (x : ℝ) : (region x).card = 2*B+1 := by
    unfold region
    rw [Int.card_Icc]
    omega
  have mem {x w : ℝ} (h : |x - w| ≤ B*period n) : digit n 0 w ∈ region x := by
    have lo := neighbor (θ := 0) h
    have hi := neighbor (θ := 0) ((abs_sub_comm _ _).le.trans h)
    exact Finset.mem_Icc.mpr ⟨sub_le_iff_le_add.mpr lo,hi⟩
  have read : Cells.Lists ((bins K n).read me) X ((2*B+1)^2) := by
    intro x
    let J := region (z x:ℂ).re ×ˢ region (z x:ℂ).im
    refine ⟨J.image (fun c => z ⁻¹' fibre K n c),
      Finset.card_image_le.trans (by simp [J,num,sq]),?_⟩
    intro y hy
    have le := near x y hy
    rw [dist_eq_norm] at le
    refine Finset.mem_image.mpr ⟨Lens.square n (z y),Finset.mem_product.mpr
      ⟨mem ((Complex.abs_re_le_norm _).trans le),mem ((Complex.abs_im_le_norm _).trans le)⟩,?_⟩
    exact Set.ext fun w => (bins_eq d₀.base.core.compact n (z y) (z w)).symm
  have h := read.price μ (by positivity) MeasurableSet.univ
  rw [probReal_univ,one_mul] at h
  exact h

theorem wide_charge [IsProbabilityMeasure μ] {ρ : Measure K} (mp : MeasurePreserving z μ ρ)
    (near : ∀ x y, y ∈ X.atPoint x → dist (z x:ℂ) (z y) ≤ band d₀*period n) :
    level ρ n ≤ Tail.H μ X + price d₀ := by
  rw [level,←Tail.pull mp]
  exact (Tail.expense _ X).trans (add_le_add le_rfl (wide_bill d₀ mp.measurable near))

theorem bin_dist (compact : IsCompact K) {x y : K} (h : y ∈ (bins K n).atPoint x) :
    dist (x:ℂ) y ≤ 2*period n :=
  Lens.square_close ((bins_eq compact _ x y).mp h).symm

theorem forward (U : List A) (hx : x ∈ I) (hy : y ∈ I) (deep : n ≤ loss φ I U)
    (close : dist x y ≤ 2*period m) :
    dist (run U x) (run U y) ≤ band d₀*period (m+n) := by
  calc
    _ ≤ d₀.data.maximum * ‖deriv (run U) y‖ * dist x y :=
      (d₀.lipschitz U (d₀.base.sys.sub hy) (d₀.base.sys.sub hx)).1
    _ ≤ d₀.data.maximum * period n * (2*period m) :=
      mul_le_mul (mul_le_mul_of_nonneg_left ((slope d₀ U hy).2.trans (tolerance_anti deep))
        (zero_le_one.trans d₀.data.large)) close dist_nonneg
          (mul_nonneg (zero_le_one.trans d₀.data.large) (period_pos _).le)
    _ = (2*d₀.data.maximum)*period (m+n) := by rw [Probe.period_sum]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (wide d₀).1 (period_pos _).le

end Split

end CutOverlaps.History.Sets
