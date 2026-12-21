import CutOverlaps.RungLevel

/-! Any number of relative levels can be summed before
taking expectations. Expensive motion pays only the
remote geometric tail. -/

noncomputable section
open Finset
namespace CutOverlaps.Dictionary.Transfer.Board

variable {K : Type*} [Fintype K] {p : Law (Space K)} (q : Board p)

def point (E : Finset ℕ) (l : ℕ) (x : Space K) :=
  (2:ℝ)^(width K+1)*extent K +
    32 * total E (Ico q.b q.T) (width K) l (q.motion x)

theorem pointwise (E : Finset ℕ) (l : ℕ) (S : Finset ℕ)
    (far : ∀ s ∈ S, s ∉ expand (width K) l E) (x : Space K) :
    ∑ s ∈ S, q.chargeAt s x ≤ q.point E l x := by
  simp only [chargeAt,sum_add_distrib,←sum_mul,←mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_right (cap_sum S (width K) q.b) (extent_nn K))
    (mul_le_mul_of_nonneg_left
      (charge (Ico q.b q.T) (width K) l far (q.motion x) (q.motion_nn x)) (by norm_num))

def bill (E : Finset ℕ) (l : ℕ) :=
  factor K * ∑ i, p.weight i * q.point E l (p.value i)

theorem partial_sum (H E : Finset ℕ) (l : ℕ)
    (far : ∀ h ∈ H, h+q.L ∉ expand (width K) l E) :
    ∑ h ∈ H, (Dyadic.euclidean K).ordinary p h ≤ q.bill E l := by
  let S := H.image (fun h => h+q.L)
  have valid : ∀ s ∈ S, s ∉ expand (width K) l E := by
    intro s hs
    obtain ⟨h,hh,rfl⟩ := mem_image.mp hs
    exact far h hh
  refine (q.collect H).trans (mul_le_mul_of_nonneg_left
    (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (p.positive i).le)
    (by unfold factor; positivity))
  have pay := q.pointwise E l S valid (p.value i)
  have inj : Set.InjOn (fun h => h+q.L) H := fun _ _ _ _ eq => Nat.add_right_cancel eq
  rw [show S = _ from rfl,sum_image inj] at pay
  exact pay

end CutOverlaps.Dictionary.Transfer.Board
