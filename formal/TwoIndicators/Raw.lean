import TwoIndicators.Rigidity
import TwoIndicators.Model

/-!
The unnormalized three-mass problem. The score is the exact
power of N/D used in the paper. Allow disjoint supports as well
as a positive overlap, and exclude only a zero denominator.
-/

noncomputable section
namespace TwoIndicators

open Set

variable {p q c d A B U V r t : ℝ}

structure Data (q A B U V : ℝ) : Prop where
  left : 0 ≤ A
  right : 0 ≤ B
  overlap : (0 < U ∧ 0 < V) ∨ (U = 0 ∧ V = 0)
  cost : 0 < disjointCost q A B U V

def score (p q c d A B U V : ℝ) : ℝ :=
  (mixture p c d A B U V ^ q / disjointCost q A B U V)^((q-1)⁻¹)

theorem Data.first (f : Data q A B U V) : 0 ≤ U :=
  f.overlap.elim (fun h => h.1.le) (fun h => h.1.ge)

theorem Data.second (f : Data q A B U V) : 0 ≤ V :=
  f.overlap.elim (fun h => h.2.le) (fun h => h.2.ge)

theorem Data.mix_nonneg (w : Arc p c d) (f : Data q A B U V) :
    0 ≤ mixture p c d A B U V :=
  add_nonneg (add_nonneg (mul_nonneg w.1.le f.left) (mul_nonneg w.2.1.le f.right))
    (gauge_nonneg p (mul_nonneg w.1.le f.first) (mul_nonneg w.2.1.le f.second))

theorem scale_cost (f : Data q A B U V) (hr : 0 < r) :
    disjointCost q (r*A) (r*B) (r*U) (r*V) = r^q * disjointCost q A B U V := by
  rw [disjointCost,disjointCost,← mul_add,← mul_add,
    Real.mul_rpow hr.le (add_nonneg f.left f.first), Real.mul_rpow hr.le f.right,
    Real.mul_rpow hr.le f.left, Real.mul_rpow hr.le (add_nonneg f.right f.second),
    ← mul_add, ← mul_add, mul_max_of_nonneg _ _ (Real.rpow_pos_of_pos hr q).le]

theorem scale_mixture (hp : 0 < p) (w : Arc p c d) (f : Data q A B U V) (hr : 0 < r) :
    mixture p c d (r*A) (r*B) (r*U) (r*V) = r * mixture p c d A B U V := by
  rw [mixture,mixture,mul_left_comm c r U,mul_left_comm d r V,
    gauge_mul p hp hr.le (mul_nonneg w.1.le f.first) (mul_nonneg w.2.1.le f.second)]
  ring

theorem score_at_unit (hpq : p.HolderConjugate q) (w : Arc p c d)
    (f : Feasible q A B U V) (he : disjointCost q A B U V = 1) :
    score p q c d A B U V = mixture p c d A B U V ^ p := by
  have he' : q*(q-1)⁻¹ = p := by
    rw [← div_eq_mul_inv,div_eq_iff hpq.symm.sub_one_pos.ne']
    linarith [hpq.mul_eq_add]
  rw [score,he,div_one,← Real.rpow_mul (mixture_pos p w f).le,he']

theorem rescale (hpq : p.HolderConjugate q) (w : Arc p c d)
    (f : Data q A B U V) :
    ∃ r : ℝ, 0 < r ∧ disjointCost q (r*A) (r*B) (r*U) (r*V) = 1 ∧
      score p q c d A B U V = mixture p c d (r*A) (r*B) (r*U) (r*V) ^ p := by
  have he : p/q = (q-1)⁻¹ := by
    rw [← one_div,div_eq_div_iff hpq.symm.ne_zero hpq.symm.sub_one_pos.ne']
    linarith [hpq.mul_eq_add]
  let r := (disjointCost q A B U V)⁻¹ ^ q⁻¹
  have hr : 0 < r := Real.rpow_pos_of_pos (inv_pos.mpr f.cost) _
  have hrq : r^q = (disjointCost q A B U V)⁻¹ :=
    Real.rpow_inv_rpow (inv_pos.mpr f.cost).le hpq.symm.ne_zero
  refine ⟨r,hr,by rw [scale_cost f hr,hrq,inv_mul_cancel₀ f.cost.ne'],?_⟩
  have h := f.mix_nonneg w
  rw [score,scale_mixture hpq.pos w f hr,div_eq_mul_inv,mul_comm,← hrq,
    ← Real.mul_rpow hr.le h,← Real.rpow_mul (mul_nonneg hr.le h),← he,
    mul_div_cancel₀ _ hpq.symm.ne_zero]

theorem Data.unit (f : Feasible q A B U V) (he : disjointCost q A B U V = 1) :
    Data q A B U V :=
  ⟨f.left,f.right,Or.inl ⟨f.first,f.second⟩,by rw [he]; norm_num⟩

theorem raw_upper {K : ℝ} (hpq : p.HolderConjugate q) (w : Arc p c d) (hK : 1 ≤ K)
    (f : Data q A B U V)
    (hbound : ∀ r : ℝ, 0 < r → Feasible q (r*A) (r*B) (r*U) (r*V) →
      mixture p c d (r*A) (r*B) (r*U) (r*V)^p ≤ K) :
    score p q c d A B U V ≤ K := by
  obtain ⟨r,hr,hcost,hscore⟩ := rescale hpq w f
  rw [hscore]
  have ha := mul_nonneg hr.le f.left
  have hb := mul_nonneg hr.le f.right
  rcases f.overlap with h|⟨hu,hv⟩
  · exact hbound r hr ((feasible_iff ha hb (mul_pos hr h.1) (mul_pos hr h.2)).2 hcost.le)
  · have hz : gauge p 0 0 = 0 := by
      simp [gauge,Real.zero_rpow hpq.ne_zero, Real.zero_rpow (inv_ne_zero hpq.ne_zero)]
    simp only [hu,hv,mul_zero,disjointCost,add_zero,max_self] at hcost
    simp only [hu,hv,mixture,mul_zero,hz,add_zero]
    apply le_trans _ hK
    exact Real.rpow_le_one (add_nonneg (mul_nonneg w.1.le ha) (mul_nonneg w.2.1.le hb))
      (disjoint_bound hpq w ha hb hcost.le) hpq.nonneg

theorem raw_equal_maximum (hpq : p.HolderConjugate q) (w : Arc p c d) :
    IsGreatest {v | ∃ A B U : ℝ, Data q A B U U ∧ v = score p q c d A B U U}
      (1+(c+d-1)^p) := by
  have hk := sub_pos.mpr (w.sum_gt hpq.lt)
  have hg : 1 ≤ 1+(c+d-1)^p := le_add_of_nonneg_right (Real.rpow_pos_of_pos hk p).le
  have hmax := equal_cost_maximum hpq w
  constructor
  · obtain ⟨a,u,f,h₁,hm⟩ := equal_cost_attains hpq w
    have hD : disjointCost q a a u u = 1 := by
      rw [disjointCost,add_comm (a^q),max_self,h₁]
    refine ⟨a,a,u,Data.unit f hD,?_⟩
    rw [score_at_unit hpq w f hD,hm,gauge_pow hpq.pos zero_le_one hk.le,Real.one_rpow]
  · rintro _ ⟨a,b,u,f,rfl⟩
    exact raw_upper hpq w hg f (fun _ _ hf => hmax.2 ⟨_,_,_,hf,rfl⟩)

theorem raw_arbitrary_maximum (hpq : p.HolderConjugate q) (w : Arc p c d)
    (ht : t ∈ Ioo (0:ℝ) 1) (he : ratioAt p q c d t = d/c) :
    IsGreatest {v | ∃ A B U V : ℝ, Data q A B U V ∧ v = score p q c d A B U V}
      (profileAt p q c d t ^ p) := by
  have hmax := arbitrary_maximum hpq w ht he
  constructor
  · obtain ⟨a,b,u,v,f,h₁,h₂,hm⟩ := peak_attains hpq w ht he
    have hD : disjointCost q a b u v = 1 := by rw [disjointCost,h₁,h₂,max_self]
    exact ⟨a,b,u,v,Data.unit f hD,by rw [score_at_unit hpq w f hD,hm]⟩
  · rintro _ ⟨a,b,u,v,f,rfl⟩
    obtain ⟨x,y,z,hz,h⟩ := (equal_cost_maximum hpq w).1
    have h₁ := hmax.2 (show 1+(c+d-1)^p ∈ _ from ⟨x,y,z,z,hz,h⟩)
    have hk := sub_pos.mpr (w.sum_gt hpq.lt)
    have hg := (le_add_of_nonneg_right (Real.rpow_pos_of_pos hk p).le).trans h₁
    exact raw_upper hpq w hg f (fun _ _ hf => hmax.2 ⟨_,_,_,_,hf,rfl⟩)

end TwoIndicators
