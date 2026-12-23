import CutOverlaps.PacketGainSlotsDimensions

/-! A bound on the true scale already bounds the number of original
letters in the separated segment. A bound on each probability of
the exterior record supplies its entropy, including fixed losses. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Phase Components TestGeometry Pressure Pressure.Interval
open scoped Pointwise

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k c a : ℕ} {B : Type}
open Filter

theorem Piece.cost_controls_length (p : Piece G) :
    p.length * (-Pressure.bits G.family.system.hi) ≤
      Pressure.loss G.family.system.scale p.value.val := by
  have e := bits_le (G.family.system.scale_pos p.value.property)
    (G.family.system.scale_bounds p.value.property).2
  rw [bits_pow] at e
  rw [Pressure.loss,mul_neg]
  exact neg_le_neg e

namespace ThreeSegment
variable {s : ThreeSegment G} {θ η width C B A : ℝ}

theorem Priced.linear (priced : s.Priced n θ width C)
    (scale : width + C ≤ A*n) (fixed : Real.sqrt n + 4*C ≤ n) :
    s.Linear n (7*θ + 2 + A/(-Pressure.bits G.family.system.hi)) := by
  intro e
  obtain ⟨x,y,z,shape,short,rate⟩ := priced.2.2 e
  have len : (y.length:ℝ) ≤ A/(-Pressure.bits G.family.system.hi)*n := by
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ (neg_pos.mpr G.family.system.bits_hi_neg)).mpr
      (y.cost_controls_length.trans (rate.trans scale))
  rw [shape]
  change _ + (((x.length+(y.length+z.length):ℕ)):ℝ) ≤ _
  push_cast
  linarith only [priced.1,priced.2.1 e,short,len,fixed]

theorem price_full (s : ThreeSegment G) :
    Dictionary.price s.ν id = ∑ e, s.ν.real {e} * (-Pressure.bits (s.ν.real {e})) := by
  classical
  have eq (e : s.E) : CollisionSum.mass (fun e => s.ν.real {e}) id e = s.ν.real {e} := by
    rw [← atom_sum]
    rfl
  rw [price_eq,CollisionSum.entropy]
  simp only [eq,Pressure.bits,mul_neg,← mul_div_assoc,Finset.sum_neg_distrib,Finset.sum_div,
    neg_div]

theorem entropy_of_light (s : ThreeSegment G)
    (atoms : ∀ e, s.ν.real {e} ≤ (2:ℝ)^(-B)) :
    B ≤ Dictionary.price s.ν id := by
  have one : ∑ e, s.ν.real {e} = 1 := by simp
  rw [price_full]
  calc
    B = ∑ e, s.ν.real {e} * B := by rw [← Finset.sum_mul,one,one_mul]
    _ ≤ _ := by
      refine Finset.sum_le_sum fun e _ => ?_
      rcases measureReal_nonneg (μ := s.ν) (s := {e}) |>.eq_or_lt with zero | pos
      · rw [← zero,zero_mul,zero_mul]
      have low := bits_le pos (atoms e)
      rw [bits_two_rpow] at low
      exact mul_le_mul_of_nonneg_left (by linarith only [low]) pos.le

theorem pay (s : ThreeSegment G) (D : ℝ) (positive : 0 < width)
    (slack : η*width + B ≤ θ*n)
    (atoms : ∀ e, s.ν.real {e} ≤ (2:ℝ)^(-((D-η)*width-B))) :
    ∃ η' : ℝ, η'*width ≤ θ*n ∧ (D-η')*width ≤ Dictionary.price s.ν id := by
  refine ⟨η+B/width,?_,?_⟩
  · rw [add_mul,div_mul_cancel₀ _ positive.ne']
    exact slack
  have eq : (D-(η+B/width))*width = (D-η)*width-B := by
    rw [sub_add_eq_sub_sub,sub_mul,div_mul_cancel₀ _ positive.ne']
  rw [eq]
  exact s.entropy_of_light atoms

end ThreeSegment
end DistinctPressure.PacketGain
