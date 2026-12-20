import TwoIndicators.Optimum

/-!
The cost comparison in Theorem 1. Since costs are inverse heights,
the optimal first-to-second cost ratio is V^p/U^p. Common mass cancels.
-/

noncomputable section
namespace TwoIndicators

open Set

variable {p q c d A B U V t : ℝ}

theorem cost_interval (hpq : p.HolderConjugate q) (w : Arc p c d) (hdc : d < c)
    (ht : t ∈ Ioo (0:ℝ) 1) (he : ratioAt p q c d t = d/c)
    (f : Feasible q A B U V) (hm : mixture p c d A B U V = profileAt p q c d t) :
    1 < V^p / U^p ∧ V^p / U^p < c^p / d^p := by
  have hr := congrArg Inv.inv (height_ratio hpq w ht he f hm)
  simp only [inv_div] at hr
  obtain ⟨h₀,h₁⟩ := peak_location hpq w hdc ht he
  have hc := Real.rpow_pos_of_pos w.1 p
  have hd := Real.rpow_pos_of_pos w.2.1 p
  have htd := mul_pos ht.1 hd
  rw [hr,one_lt_div htd,div_lt_div_iff₀ htd hd]
  constructor
  · linarith only [h₁, congrArg (t * ·) w.2.2]
  · linarith only [mul_lt_mul_of_pos_right h₀ (mul_pos hc hd)]

theorem equal_angle_bound (hpq : p.HolderConjugate q) (w : Arc p c d)
    (f : Feasible q A B U U) :
    mixture p c d A B U U ≤ profileAt p q c d (c^p) := by
  obtain ⟨s,_,h,hF⟩ := overlap_bound hpq w f
  rw [Real.mul_rpow w.1.le f.first.le, Real.mul_rpow w.2.1.le f.first.le,
    ← add_mul,w.2.2,one_mul,mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos f.first p).ne'] at h
  exact h ▸ hF

theorem strict_gain (hpq : p.HolderConjugate q) (w : Arc p c d) (hdc : d < c)
    (ht : t ∈ Ioo (0:ℝ) 1) (he : ratioAt p q c d t = d/c) :
    1+(c+d-1)^p < (profileAt p q c d t)^p := by
  obtain ⟨a,u,f,_,hm⟩ := equal_cost_attains hpq w
  have h₁ := (peak_location hpq w hdc ht he).2
  have hs := (arc_parameter hpq.lt w).1
  have hf := peak_strict hpq w ht he ⟨hs.1.le,hs.2.le⟩ h₁.ne'
  have h := Real.rpow_lt_rpow (mixture_pos p w f).le
    ((equal_angle_bound hpq w f).trans_lt hf) hpq.pos
  rwa [hm,gauge_pow hpq.pos zero_le_one (sub_nonneg.mpr (w.sum_gt hpq.lt).le),
    Real.one_rpow] at h

theorem equal_cost_forced (hpq : p.HolderConjugate q) (w : Arc p c c)
    (f : Feasible q A B U V) (hm : mixture p c c A B U V = profileAt p q c c (1/2)) :
    U = V := by
  have ht : (1/2:ℝ) ∈ Ioo (0:ℝ) 1 := by constructor <;> norm_num
  have h := height_ratio hpq w ht (center_uniform hpq w) f hm
  have hv := Real.rpow_pos_of_pos f.second p
  have hc := Real.rpow_pos_of_pos w.1 p
  rw [show (1:ℝ)-1/2=1/2 by norm_num,div_self (by positivity),div_eq_one_iff_eq hv.ne'] at h
  exact le_antisymm
    ((Real.rpow_le_rpow_iff f.first.le f.second.le hpq.pos).mp h.le)
    ((Real.rpow_le_rpow_iff f.second.le f.first.le hpq.pos).mp h.ge)

theorem uniform_value (hpq : p.HolderConjugate q) (w : Arc p c c) :
    (profileAt p q c c (1/2))^p = 1+(c+c-1)^p := by
  have ht : (1/2:ℝ) ∈ Ioo (0:ℝ) 1 := by constructor <;> norm_num
  have he := center_uniform hpq w
  obtain ⟨a,b,u,v,f,_,_,hm⟩ := peak_attains hpq w ht he
  have hh := equal_cost_forced hpq w f hm
  subst v
  apply le_antisymm
  · exact (equal_cost_maximum hpq w).2 ⟨a,b,u,f,by rw [hm]⟩
  · obtain ⟨x,y,z,hf,h⟩ := (equal_cost_maximum hpq w).1
    exact (arbitrary_maximum hpq w ht he).2 ⟨x,y,z,z,hf,h⟩

theorem height_conversion (hp : 0 < p) {h g z : ℝ}
    (hh : 0 < h) (hg : 0 < g) (hz : 0 < z) :
    (h^p⁻¹*z)^p / (g^p⁻¹*z)^p = h / g := by
  rw [Real.mul_rpow (by positivity) hz.le,Real.mul_rpow (by positivity) hz.le,
    Real.rpow_inv_rpow hh.le hp.ne',Real.rpow_inv_rpow hg.le hp.ne',
    mul_div_mul_right _ _ (Real.rpow_pos_of_pos hz p).ne']

end TwoIndicators
