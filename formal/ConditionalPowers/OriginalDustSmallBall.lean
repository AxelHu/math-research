import ConditionalPowers.OriginalDustBlocks
import ConditionalPowers.OriginalDustLattice
import Mathlib.Tactic
noncomputable section
open Set Function Filter Topology MeasureTheory Metric
open scoped ENNReal
namespace ConditionalPowers.OriginalDustSmallBall
open OriginalDustWords OriginalDustSource OriginalDustBlocks OriginalDustLattice
theorem balls (t:ℝ) {n:ℕ} (w:Word n) (y r:ℝ):
    place t w ⁻¹' ball y r=ball (4^n*y-3*OriginalDustSource.score t w) (4^n*r):=by
  ext x
  simp only [mem_preimage,mem_ball,Real.dist_eq,place]
  have e:(3*OriginalDustSource.score t w+x)/4^n-y=(x-(4^n*y-3*OriginalDustSource.score t w))/4^n:=by field_simp;ring
  rw [e,abs_div,abs_of_pos (by positivity : 0<(4:ℝ)^n),div_lt_iff₀ (by positivity),mul_comm r]
theorem visible {t:ℝ} (pos:0≤t) (two:t≤2) {n:ℕ} {w:Word n} {r y:ℝ} (small:r≤(4^n)⁻¹)
    {x:ℝ} (hx:x∈K t) (h:place t w x∈ball y r):w∈window t n (4^n*y/3) 2:=by
  apply Finset.mem_filter.mpr;refine ⟨Finset.mem_univ _,?_⟩
  have mem: x∈ball (4^n*y-3*OriginalDustSource.score t w) (4^n*r):=balls t w y r ▸ (show x∈place t w ⁻¹' ball y r from h)
  obtain ⟨z,hz⟩:=hx
  have b:=bounds pos z;rw [hz] at b
  have up:4^n*r≤1:=by calc (4:ℝ)^n*r≤4^n*(4^n)⁻¹:=mul_le_mul_of_nonneg_left small (by positivity)
                           _=1:=mul_inv_cancel₀ (by positivity)
  have dd:=abs_lt.mp (show |x-(4^n*y-3*OriginalDustSource.score t w)|<4^n*r from mem_ball.mp mem)
  change |OriginalDustSource.score t w-4^n*y/3|≤2
  apply abs_le.mpr;constructor <;> linarith
theorem block {t:ℝ} (pos:0≤t) (two:t≤2) {n M:ℕ} (h:Burst t n M) (y r:ℝ) (small:r≤(4^n)⁻¹) {Z:ℝ≥0∞}
    (cap:∀ z,law t (ball z (4^n*r))≤Z):law t (ball y r)≤((4:ℝ≥0∞)⁻¹)^n*(M:ℝ≥0∞)*Z:=by
  classical
  let W:=window t n (4^n*y/3) 2
  let μ:=law t
  have each (w:Word n):((μ.map (place t w)) (ball y r)) ≤ (if w∈W then Z else 0):=by
    rw [Measure.map_apply (placeM _ _) measurableSet_ball];by_cases mem:w∈W
    · rw [if_pos mem,balls];exact cap _
    · rw [if_neg mem];apply le_of_eq
      apply measure_mono_null (t:= (K t)ᶜ) _ (ae_iff.mp (carried t))
      intro x hx hk;exact mem (visible pos two small hk hx)
  have eq:=congrArg (fun ν:Measure ℝ=>ν (ball y r)) (original t n)
  have e:law t (ball y r)=∑ w:Word n,((4:ℝ≥0∞)⁻¹)^n*(μ.map (place t w)) (ball y r):=by simpa only [Measure.coe_finset_sum,Finset.sum_apply,Measure.smul_apply,smul_eq_mul] using eq
  have ww:W.card≤M:=h _
  exact le_trans e.le (calc
      ∑ w:Word n,((4:ℝ≥0∞)⁻¹)^n*(μ.map (place t w)) (ball y r)≤∑ w:Word n,((4:ℝ≥0∞)⁻¹)^n*(if w∈W then Z else 0):=Finset.sum_le_sum (fun w _=>mul_le_mul_right (each w) _)
      _=((4:ℝ≥0∞)⁻¹)^n*(W.card:ℝ≥0∞)*Z:=by rw [←Finset.mul_sum];simp [Finset.sum_ite_mem,nsmul_eq_mul,mul_assoc]
      _≤_:=mul_le_mul_left (mul_le_mul_right (by exact_mod_cast ww) _) _)
theorem iterate {t:ℝ} (ht:0≤t) (hl:t≤2) {n M:ℕ} (good:Burst t n M) (b:ℕ) (y:ℝ):
    law t (ball y (((4:ℝ)^n)⁻¹^b))≤((((4:ℝ≥0∞)⁻¹)^n)*(M:ℝ≥0∞))^b:=by
  induction b generalizing y with
  | zero=>simpa only [pow_zero] using (prob_le_one (μ:=law t) (s:=ball y 1))
  | succ b ih=>
    have pos:0<(4:ℝ)^n:=by positivity
    have inv:0<((4:ℝ)^n)⁻¹:=inv_pos.mpr pos
    have one:((4:ℝ)^n)⁻¹≤1:=inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    have small:((4:ℝ)^n)⁻¹^(b+1)≤((4:ℝ)^n)⁻¹:=by rw [pow_succ];simpa using mul_le_mul_of_nonneg_right (pow_le_one₀ inv.le one) inv.le
    have eq:(4:ℝ)^n*((4:ℝ)^n)⁻¹^(b+1)=((4:ℝ)^n)⁻¹^b:=by rw [pow_succ',←mul_assoc,mul_inv_cancel₀ pos.ne',one_mul]
    rw [pow_succ' ((((4:ℝ≥0∞)⁻¹)^n)*(M:ℝ≥0∞))]
    exact block ht hl good _ _ small (fun z=>by rw [eq];exact ih z)
#print axioms iterate
end ConditionalPowers.OriginalDustSmallBall
