import CutOverlaps.PacketGainBlTransfer
import Mathlib.Topology.UnitInterval

/-! The number of steps needed to propagate a nonzero value
and the covering by disks are both independent of the word. -/

noncomputable section
open Set Metric Complex InnerProductSpace
namespace DistinctPressure.PacketGain.Localization

variable {c z y w : ℂ} {r R A B : ℝ} {f : ℂ → ℂ}

variable {k : ℕ}

def pt (x : unitInterval) : ℂ := (x.val : ℂ)

theorem pt_dist (x y : unitInterval) : dist (pt x) (pt y) = dist x y :=
  by rw [pt,pt,dist_eq_norm,←Complex.ofReal_sub,Complex.norm_real,Subtype.dist_eq,dist_eq_norm]

theorem unit_bound (x y : unitInterval) : dist x y ≤ 1 := by
  rw [Subtype.dist_eq,Real.dist_eq,abs_le]
  constructor <;> linarith only [x.2.1,x.2.2,y.2.1,y.2.2]

theorem last_step (x y : unitInterval) (hr : 0 < r) (hR : 0 ≤ R)
    (near : dist x y ≤ R + r) :
    ∃ z : unitInterval, dist x z ≤ R ∧ dist z y ≤ r := by
  by_cases done : dist x y ≤ r
  · exact ⟨x,by simpa using hR,done⟩
  rw [Subtype.dist_eq,Real.dist_eq,abs_le] at near done
  push Not at done
  rcases lt_or_ge (x.val-y.val) (-r) with lt | ge
  · refine ⟨⟨y.val-r,by constructor <;> linarith only [hr,x.2.1,y.2.2,lt]⟩,?_⟩
    simp only [Subtype.dist_eq,Real.dist_eq,abs_le]
    constructor <;> constructor <;> linarith only [lt,near,hR,hr]
  specialize done ge
  refine ⟨⟨y.val+r,by constructor <;> linarith only [hr,y.2.1,x.2.2,done]⟩,?_⟩
  simp only [Subtype.dist_eq,Real.dist_eq,abs_le]
  constructor <;> constructor <;> linarith only [done,near,hR,hr]

def Tube (f : ℂ → ℂ) (r A : ℝ) := ∀ x : unitInterval, Bounded f (pt x) r A

theorem Tube.chain (hf : Tube f r A) (hr : 0 < r) (x y : unitInterval)
    (anchor : A < (2:ℝ)^k * ‖f (pt x)‖)
    (m : ℕ) (near : dist x y ≤ (m:ℝ)*r) :
    ∃ z, dist z (pt y) ≤ r ∧ A < (2:ℝ)^(2^m*k) * ‖f z‖ := by
  induction m generalizing y with
  | zero =>
    simp only [Nat.cast_zero,zero_mul] at near
    exact ⟨pt x,by rw [pt_dist]; exact near.trans hr.le,by simpa using anchor⟩
  | succ m ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at near
    obtain ⟨u,h₁,h₂⟩ := last_step x y hr (by positivity) near
    obtain ⟨z,pos,hz⟩ := ih u h₁
    rw [pow_succ',mul_assoc]
    exact (hf y).transfer hr ((dist_triangle z (pt u) (pt y)).trans
      (by rw [pt_dist]; linarith only [pos,h₂])) hz

end DistinctPressure.PacketGain.Localization
