import CornerCosts
import CornerSeparation
import Mathlib.MeasureTheory.Covering.DensityTheorem

/-! A point collision produces nearby exact roots at each sufficiently
deep level. The roots cut definite holes out of any fixed separation class. -/
noncomputable section
namespace CornerProjection
open Set Filter MeasureTheory MeasureTheory.Measure Metric Topology
open scoped ENNReal NNReal MeasureTheory

open MultiplicativeConvolutions
namespace Ratio
variable (p : Ratio)

def spaced (c : ℝ) : Set ℝ :=
  {t | ∀ n, ∀ i j : Word n, i ≠ j → c*p.d^n ≤ |p.start t n i - p.start t n j|}

theorem spaced_of_positive {t : ℝ} (ht : 0 < p.critical t) :
    ∃ c > 0, t ∈ p.spaced c := by
  have hm := Tent.positive (p.compact_image t) ht (s:=p.exponent 4) (fun U => p.image_price U)
  obtain ⟨c,hc,h⟩ := Tent.separation (p.compact_image t) hm
  exact ⟨c,hc,fun n => h (p.start t n) (pow_pos p.pos n) (p.price_level n)
    (fun _ hx => p.decompose t hx n)⟩

theorem vector_address {z : ℝ × ℝ} (hz : z ∈ p.dust) (n : ℕ) :
    ∃ w : Word n, ∃ q ∈ p.dust, ∀ s, proj s z = p.start s n w + p.d^n * proj s q := by
  induction n generalizing z with
  | zero => exact ⟨Fin.elim0,z,hz,fun _ => by simp [start]⟩
  | succ n ih =>
    rcases hz with ⟨⟨u,hu⟩,⟨v,hv⟩⟩
    let q := (p.binary.code (CompactSubsystemCoding.tail u),
      p.binary.code (CompactSubsystemCoding.tail v))
    have hq : q ∈ p.dust := ⟨⟨_,rfl⟩,⟨_,rfl⟩⟩
    obtain ⟨w,y,hy,he⟩ := ih hq
    let i := digits.symm (u 0,v 0)
    have hx : z = p.liftDigit i q := by
      apply Prod.ext
      · rw [← hu]
        simpa [i,liftDigit,letter,q] using p.binary_step u
      · rw [← hv]
        simpa [i,liftDigit,letter,q] using p.binary_step v
    refine ⟨Fin.cons i w,y,hy,fun s => ?_⟩
    rw [hx,← p.commutes,he,start,pow_succ']
    simp only [piece,Fin.cons_zero,Fin.cons_succ]
    ring

theorem component_dist {a b : ℝ} (ha : a ∈ p.K) (hb : b ∈ p.K) :
    |a-b| ≤ 1 := by
  obtain ⟨ha₁,ha₂⟩ := p.bound ha
  obtain ⟨hb₁,hb₂⟩ := p.bound hb
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem hole_at {z y : ℝ × ℝ} (hz : z ∈ p.dust) (hy : y ∈ p.dust) {t : ℝ}
    (he : proj t z = proj t y) (hd : 0 < |z.2-y.2|) {c : ℝ} (hc : 0 < c) (n : ℕ)
    (hsmall : p.d^n < |z.2-y.2|/2) :
    ∃ w : ℝ, |w-t| ≤ p.d^n*(1+|t|)/(|z.2-y.2|/2) ∧
      Disjoint (closedBall w (c/4*p.d^n)) (p.spaced c) := by
  obtain ⟨u,a,ha,hu⟩ := p.vector_address hz n
  obtain ⟨v,b,hb,hv⟩ := p.vector_address hy n
  let B := z.2-y.2-p.d^n*(a.2-b.2)
  let D := p.start t n u - p.start t n v
  have hp := pow_pos p.pos n
  have hd₁ := p.component_dist hz.2 hy.2
  have hB : |z.2-y.2|/2 < |B| ∧ |B| ≤ 2 := by
    have hk : |p.d^n*(a.2-b.2)| ≤ p.d^n := by
      rw [abs_mul,abs_of_pos hp]
      exact mul_le_of_le_one_right hp.le (p.component_dist ha.2 hb.2)
    unfold B
    constructor
    · linarith [abs_sub_abs_le_abs_sub (z.2-y.2) (p.d^n*(a.2-b.2))]
    · linarith [abs_sub (z.2-y.2) (p.d^n*(a.2-b.2))]
  have hpB : 0 < |B| := (half_pos hd).trans hB.1
  have hlin (s : ℝ) : p.start s n u - p.start s n v = D + (s-t)*B := by
    unfold D B
    have h₁ := hu s
    have h₂ := hv s
    have h₃ := hu t
    have h₄ := hv t
    unfold proj at h₁ h₂ h₃ h₄
    linarith
  have hne : u ≠ v := by
    intro h
    have hm := hlin (t+1)
    unfold D at hm
    rw [h,sub_self,sub_self,add_sub_cancel_left,one_mul,zero_add] at hm
    exact (abs_pos.mp hpB) hm.symm
  have hD : |D| ≤ p.d^n*(1+|t|) := by
    have hq : D = p.d^n*((b.1-a.1)+t*(b.2-a.2)) := by
      rw [hu,hv] at he
      unfold D
      unfold proj at he
      linarith
    rw [hq,abs_mul,abs_of_pos hp]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) hp.le
    rw [abs_mul]
    exact add_le_add (p.component_dist hb.1 ha.1)
      (mul_le_of_le_one_right (abs_nonneg _) (p.component_dist hb.2 ha.2))
  let w := t-D/B
  refine ⟨w,?_,?_⟩
  · unfold w
    rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_div]
    exact div_le_div₀ ((abs_nonneg _).trans hD) hD (half_pos hd) hB.1.le
  · apply Set.disjoint_left.mpr
    intro s hs hs'
    have he' : p.start s n u - p.start s n v = (s-w)*B := by
      rw [hlin]
      have hn := abs_pos.mp hpB
      unfold w
      field_simp
      ring
    have h := hs' n u v hne
    rw [he',abs_mul] at h
    have hsw : |s-w| ≤ c/4*p.d^n := by simpa only [mem_closedBall,Real.dist_eq] using hs
    have hu' := mul_le_mul hsw hB.2 (abs_nonneg _) (by positivity)
    linarith [mul_pos hc hp]

end Ratio
end CornerProjection
