import CornerLevels

/-! Exact word overlap makes the critical measure vanish. The next
statement produces such a word by an intermediate value argument. -/
noncomputable section
namespace CornerProjection.Ratio
open Set Filter MeasureTheory Metric Topology
open scoped ENNReal NNReal MeasureTheory
open MultiplicativeConvolutions CompactSubsystemCoding

variable (p : Ratio)

theorem exact_zero {t : ℝ} {n : ℕ} {u v : Word n} (hne : u ≠ v)
    (he : p.start t n u = p.start t n v) : p.critical t = 0 := by
  classical
  let A := Finset.univ.image (p.start t n)
  let f (b : ℝ) (x : ℝ) := b + p.d^n*x
  have fewer : A.card < 4^n := by
    have card : (Finset.univ : Finset (Word n)).card = 4^n := by
      rw [Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
    rw [← card]
    exact lt_of_le_of_ne Finset.card_image_le
      (fun h => hne (Finset.injOn_of_card_image_eq h (Finset.mem_univ _) (Finset.mem_univ _) he))
  have cost (b : ℝ) :
      μH[p.exponent 4] (f b '' p.image t) ≤ ((4:ℝ≥0∞)^n)⁻¹ * p.critical t := by
    let k : ℝ≥0 := ⟨p.d^n,pow_nonneg p.pos.le n⟩
    have hf : LipschitzWith k (f b) := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      change dist (b+p.d^n*x) (b+p.d^n*y) ≤ p.d^n * dist x y
      rw [Real.dist_eq,Real.dist_eq,add_sub_add_left_eq_sub,← mul_sub,abs_mul,
        abs_of_pos (pow_pos p.pos n)]
    have hk : (k : ℝ≥0∞) = ENNReal.ofReal (p.d^n) :=
      (ENNReal.ofReal_eq_coe_nnreal (pow_nonneg p.pos.le n)).symm
    have hh := hf.hausdorffMeasure_image_le (p.exponent_pos (m:=4) (by decide)).le (p.image t)
    rwa [hk,p.mass_scale] at hh
  have cover : p.image t ⊆ ⋃ b ∈ A, f b '' p.image t := by
    intro x hx
    obtain ⟨w,y,hy,rfl⟩ := p.decompose t hx n
    exact mem_biUnion (Finset.mem_image_of_mem _ (Finset.mem_univ w)) ⟨y,hy,rfl⟩
  have bound : p.critical t ≤ (A.card:ℝ≥0∞) * ((4:ℝ≥0∞)^n)⁻¹ * p.critical t := by
    apply (measure_mono cover).trans
    apply (measure_biUnion_finset_le A _).trans
    refine (Finset.sum_le_sum (fun b _ => cost b)).trans_eq ?_
    rw [Finset.sum_const,nsmul_eq_mul,mul_assoc]
  have h₀ : (A.card : ℝ≥0∞) < (4:ℝ≥0∞)^n := by exact_mod_cast fewer
  have h₁ : (4:ℝ≥0∞)^n ≠ 0 := by positivity
  have h₂ : (4:ℝ≥0∞)^n ≠ ⊤ := by finiteness
  have h₃ := ENNReal.mul_lt_mul_left (ENNReal.inv_ne_zero.mpr h₂)
    (ENNReal.inv_ne_top.mpr h₁) h₀
  rw [ENNReal.mul_inv_cancel h₁ h₂] at h₃
  by_contra hh
  have ht := ENNReal.mul_lt_mul_left hh (p.critical_finite t) h₃
  rw [one_mul] at ht
  exact ht.not_ge bound

def topLetter : Fin 4 := digits.symm (1,1)
def bottomLetter : Fin 4 := digits.symm (0,0)
def leftLetter : Fin 4 := digits.symm (0,1)
def rightLetter : Fin 4 := digits.symm (1,0)

theorem extremes (t : ℝ) (n : ℕ) :
    p.start t n (fun _ => bottomLetter) = 0 ∧
    p.start t n (fun _ => topLetter) = (1+t)*(1-p.d^n) := by
  induction n with
  | zero => simp [start]
  | succ n ih =>
    rw [start,start,ih.1,ih.2]
    simp only [piece,offset,topLetter,bottomLetter,Equiv.apply_symm_apply,
      bit,pow_succ']
    norm_num
    ring

theorem overlap_root {i j : Fin 4} (hij : i ≠ j) {t : ℝ} {n : ℕ}
    (h : p.offset t j - p.offset t i = p.d*(1+t)*(1-p.d^n)) :
    p.critical t = 0 := by
  let u : Word (n+1) := Fin.cons i (fun _ => topLetter)
  let v : Word (n+1) := Fin.cons j (fun _ => bottomLetter)
  have hn : u ≠ v := by
    intro he
    exact hij (by simpa [u,v] using congrFun he 0)
  apply p.exact_zero hn
  simp only [u,v,start,Fin.cons_zero,Fin.cons_succ,(p.extremes t n).1,(p.extremes t n).2,
    piece]
  linarith

end CornerProjection.Ratio
