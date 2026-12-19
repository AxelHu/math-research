import PeakCoeff.Window.Periodic
import PeakCoeff.Window.Exterior

/-! Extend a pair of alternating inverse equations to a periodic
function on the entire circle. -/

noncomputable section
namespace PeakWindow
open PeakDigits Real Set

structure LocalBranch (s : ℕ) (δ : ℝ) (H : ℝ → ℝ) : Prop where
  bound : Controlled (arc s) (rate s) H
  low : ∀ y∈Icc (left s) (-contact s),
    H y = candidate δ H (raise s y) - mean s δ
  high : ∀ y∈Icc (-contact s) (contact s),
    H y = candidate δ H (pull s y) - mean s δ

def fullArc (s : ℕ) := Icc (-contact s) (-contact s+2*π)
def liftBranch (s : ℕ) (δ : ℝ) (H : ℝ → ℝ) (y : ℝ) :=
  candidate δ H (pull s y) - mean s δ

theorem observable_bound (δ x y : ℝ) : |observable δ x-observable δ y|≤|x-y| := by
  simpa only [observable,add_sub_add_right_eq_sub] using abs_cos_sub_cos_le (x+δ) (y+δ)

variable {s : ℕ} (hs : 3≤s)
include hs

theorem pull_full : pull s (-contact s+2*π)=contact s := by
  rw [pull,div_eq_iff (positive hs).ne']
  linarith only [contact_eq s]

theorem lift_mem {y : ℝ} (hy : y∈fullArc s) : pull s y∈arc s := by
  have hm : Monotone (pull s) :=
    fun _ _ h => div_le_div_of_nonneg_right (sub_le_sub h le_rfl) (positive hs).le
  exact ⟨(pull_left hs).symm.le.trans (hm hy.1),(hm hy.2).trans (pull_full hs).le⟩

theorem down_mem {x : ℝ} (hx : x∈arc s) : (s:ℝ)*x+π∈fullArc s := by
  have hl := mul_le_mul_of_nonneg_left hx.1 (positive hs).le
  have hu := mul_le_mul_of_nonneg_left hx.2 (positive hs).le
  unfold left at hl
  constructor <;> linarith only [hl,hu,contact_eq s,edge_eq hs]

namespace LocalBranch
variable {δ : ℝ} {H : ℝ → ℝ} (h : LocalBranch s δ H)
include h

theorem lifted : Controlled (fullArc s) (rate s) (liftBranch s δ H) := by
  intro x hx y hy
  let u := pull s x
  let v := pull s y
  have hb := h.bound _ (lift_mem hs hx) _ (lift_mem hs hy)
  have he : |u-v|=|x-y|/(s:ℝ) := by
    unfold u v pull
    rw [←sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos (positive hs)]
  unfold liftBranch candidate
  rw [sub_sub_sub_cancel_right,add_sub_add_comm]
  refine (abs_add_le _ _).trans
    ((add_le_add (observable_bound δ _ _) hb).trans ?_)
  change |u-v| + rate s * |u-v| ≤ rate s * |x-y|
  rw [he]
  have hp := positive hs
  apply le_of_eq
  field_simp
  linarith only [congrArg (fun t => t*|x-y|) (rate_mul hs)]

theorem ends : liftBranch s δ H (-contact s)=liftBranch s δ H (-contact s+2*π) := by
  have ht := (neg_nonpos.mpr (contact_pos s).le).trans (contact_pos s).le
  have he := (h.high _ ⟨le_rfl,ht⟩).symm.trans (h.low _ ⟨(left_lt hs).le,le_rfl⟩)
  rw [raise_left hs] at he
  rw [liftBranch,liftBranch,pull_full hs]
  exact he

theorem extension (hd : δ∈Icc 0 (π/4)) : ∃ V, Branch s δ V := by
  obtain ⟨V,hp,hv,he⟩ := periodic_lipschitz (a:=-contact s) (p:=2*π)
    (by positivity) (rate_pos hs).le (h.lifted hs) (h.ends hs)
  have hi (x : ℝ) (hx : x∈arc s) : V x = H x := by
    rcases le_total (-contact s) x with h₁|h₁
    · have hm : x∈fullArc s := ⟨h₁,by linarith [hx.2,contact_le hs,pi_pos]⟩
      exact (he x hm).trans (h.high _ ⟨h₁,hx.2⟩).symm
    · have hm : x+2*π∈fullArc s :=
        ⟨by linarith [hx.1,left_bound hs,contact_pos s,pi_pos],by linarith⟩
      rw [←hp x,he _ hm,liftBranch,show pull s (x+2*π)=raise s x by unfold pull raise; ring]
      exact (h.low _ ⟨hx.1,h₁⟩).symm
  refine ⟨V,hd,hv,hp,fun x hx => ?_⟩
  rw [level,he _ (down_mem hs hx),liftBranch,pull,add_sub_cancel_right,
    mul_div_cancel_left₀ _ (positive hs).ne',candidate,candidate,hi _ hx]
  ring

end LocalBranch
end PeakWindow
