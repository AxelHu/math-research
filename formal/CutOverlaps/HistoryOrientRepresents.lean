import CutOverlaps.HistoryOrientAuxiliary

/-! A lifted sum represents the derivative itself in dimension
two and its norm in dimension one. -/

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

open DistinctPressure.PacketGain.Probe (scalar)
open Angles (radial)
variable {E : Type} [MeasurableSpace E] [MeasurableSingletonClass E] [Fintype E]
  (μ : Measure E) [IsProbabilityMeasure μ] {C η : ℝ}

def Represents (D : ℝ) (x u : ℂ) : Prop :=
  ‖Complex.exp x‖ = ‖u‖ ∧ (D ≠ 1 → Complex.exp x = u)

theorem Represents.of_eq {x u : ℂ} (h : Complex.exp x = u) :
    Represents D x u := ⟨congrArg norm h,fun _ => h⟩

theorem Represents.add {x y u v : ℂ} (h : Represents D x u) (g : Represents D y v) :
    Represents D (x+y) (u*v) := by
  unfold Represents
  rw [Complex.exp_add,norm_mul,norm_mul,h.1,g.1]
  exact ⟨rfl,fun ne => by rw [h.2 ne,g.2 ne]⟩

theorem Represents.re {x u : ℂ} (h : Represents D x u) : (Complex.log u).re = x.re := by
  rw [Complex.log_re,← h.1,Complex.norm_exp,Real.log_exp]

variable (P : Cells E) (f t d : E → ℂ)
    (fixed : ∀ x y, y ∈ P.atPoint x → t y = t x)
    (bound : ∀ x, |(f x+t x).im| ≤ C)
    (near : ∀ x, ∃ w, Represents D w (d x) ∧ dist w (f x+t x) ≤ period N)

include fixed bound near in
theorem auxiliary (nn : 0 ≤ C) :
    entropy μ univ (Dictionary.label (fun x => planeBin N (f x))) P ≤
      entropy μ univ (scalar N (radial ∘ d)) P + (N - bits (2*C+4)) +
        PlaneGain.surcharge 0 := by
  let r := fun x => (f x + t x).im
  let g := fun x => (⟨(Complex.log (d x)).re,r x⟩ : ℂ)
  let R := scalar N (radial ∘ d)
  let S := scalar N r
  refine le_trans ?_ (add_le_add ((Dictionary.Shared.pair μ R S P).trans
    (add_le_add le_rfl (scalar_cost μ r P N nn bound))) le_rfl)
  refine PlaneGain.transfer (MeasurePreserving.id μ) (R.pair S) P P
    (fun _ => Subset.rfl) f g ?_ t fixed ?_
  · intro x y hy
    exact ⟨log_modulus _ _ (Phase.close (congrFun hy.1 ())),Phase.close (congrFun hy.2 ())⟩
  intro x
  obtain ⟨w,hw,small⟩ := near x
  refine ⟨0,by simp,?_⟩
  simp only [id_eq,Int.cast_zero,zero_mul,add_zero,dist_eq_norm]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re,Complex.sub_im]
  change |(Complex.log (d x)).re - (f x+t x).re| + |r x - r x| ≤ period N
  rw [sub_self,abs_zero,add_zero,hw.re]
  exact (PlaneGain.near_of_dist small).1

end CutOverlaps.History.Oriented
