import TwoIndicators.Location

/-!
A normalized maximum for arbitrary costs. The peak parameter
is forced in every equality case. Converting overlap coordinates
to positive heights gives the unique optimal height ratio.
-/

noncomputable section
namespace TwoIndicators

open Set

variable {p q c d A B U V s t : ℝ}

theorem peak_location (hpq : p.HolderConjugate q) (w : Arc p c d) (hdc : d < c)
    (ht : t ∈ Ioo (0:ℝ) 1) (he : ratioAt p q c d t = d/c) :
    1/2 < t ∧ t < c^p := by
  have h₀ : (1/2:ℝ) ∈ Ioo (0:ℝ) 1 := by constructor <;> norm_num
  have h₁ := (arc_parameter hpq.lt w).1
  have h := ratioAt_strict hpq w
  exact ⟨(h.lt_iff_gt ht h₀).mp (by rw [he]; exact center_positive hpq w hdc),
    (h.lt_iff_gt h₁ ht).mp (by rw [he]; exact unit_negative hpq w hdc)⟩

theorem peak_uniform (hpq : p.HolderConjugate q) (w : Arc p c c)
    (ht : t ∈ Ioo (0:ℝ) 1) (he : ratioAt p q c c t = c/c) :
    t = 1/2 := by
  have h₀ : (1/2:ℝ) ∈ Ioo (0:ℝ) 1 := by constructor <;> norm_num
  exact (ratioAt_strict hpq w).injOn ht h₀ (he.trans (center_uniform hpq w).symm)

theorem peak_strict (hpq : p.HolderConjugate q) (w : Arc p c d)
    (ht : t ∈ Ioo (0:ℝ) 1) (he : ratioAt p q c d t = d/c)
    (hs : s ∈ Icc (0:ℝ) 1) (hne : s ≠ t) :
    profileAt p q c d s < profileAt p q c d t := by
  obtain ⟨hl,hr⟩ := profile_unimodal hpq w ht he
  rcases lt_or_gt_of_ne hne with h|h
  · exact hl ⟨hs.1,h.le⟩ ⟨ht.1.le,le_rfl⟩ h
  · exact hr ⟨le_rfl,ht.2.le⟩ ⟨h.le,hs.2⟩ h

theorem overlap_bound (hpq : p.HolderConjugate q) (w : Arc p c d)
    (f : Feasible q A B U V) :
    ∃ s ∈ Ioo (0:ℝ) 1, s = (c*U)^p / ((c*U)^p+(d*V)^p) ∧
      mixture p c d A B U V ≤ profileAt p q c d s := by
  obtain ⟨R,S,h,hR,hF⟩ := mixture_le_profile hpq w f
  obtain ⟨hs,e₁,e₂⟩ := arc_parameter hpq.symm.lt h
  exact ⟨R^q,hs,hR,by rwa [profileAt,e₁,e₂]⟩

theorem peak_bound (hpq : p.HolderConjugate q) (w : Arc p c d)
    (ht : t ∈ Ioo (0:ℝ) 1) (he : ratioAt p q c d t = d/c)
    (f : Feasible q A B U V) :
    mixture p c d A B U V ≤ profileAt p q c d t := by
  obtain ⟨s,hs,_,hF⟩ := overlap_bound hpq w f
  rcases eq_or_ne s t with h|h
  · exact h ▸ hF
  · exact hF.trans (peak_strict hpq w ht he ⟨hs.1.le,hs.2.le⟩ h).le

theorem peak_attains (hpq : p.HolderConjugate q) (w : Arc p c d)
    (ht : t ∈ Ioo (0:ℝ) 1) (he : ratioAt p q c d t = d/c) :
    ∃ A B U V : ℝ, Feasible q A B U V ∧
      (A+U)^q + B^q = 1 ∧ A^q + (B+V)^q = 1 ∧
      mixture p c d A B U V = profileAt p q c d t := by
  obtain ⟨a,b,u,v,f,h₁,h₂,hF⟩ := profile_le_mixture hpq w (parameter_arc hpq.symm.lt ht)
  exact ⟨a,b,u,v,f,h₁,h₂,le_antisymm (peak_bound hpq w ht he f) hF⟩

theorem mixture_pos (p : ℝ) (w : Arc p c d) (f : Feasible q A B U V) :
    0 < mixture p c d A B U V :=
  add_pos_of_nonneg_of_pos (add_nonneg (mul_nonneg w.1.le f.left)
    (mul_nonneg w.2.1.le f.right))
    (gauge_pos p (mul_pos w.1 f.first) (mul_pos w.2.1 f.second))

theorem arbitrary_maximum (hpq : p.HolderConjugate q) (w : Arc p c d)
    (ht : t ∈ Ioo (0:ℝ) 1) (he : ratioAt p q c d t = d/c) :
    IsGreatest {v | ∃ A B U V : ℝ, Feasible q A B U V ∧ v = (mixture p c d A B U V)^p}
      ((profileAt p q c d t)^p) := by
  constructor
  · obtain ⟨a,b,u,v,f,_,_,h⟩ := peak_attains hpq w ht he
    exact ⟨a,b,u,v,f,by rw [h]⟩
  · rintro _ ⟨a,b,u,v,f,rfl⟩
    exact Real.rpow_le_rpow (mixture_pos p w f).le (peak_bound hpq w ht he f) hpq.nonneg

theorem peak_forced (hpq : p.HolderConjugate q) (w : Arc p c d)
    (ht : t ∈ Ioo (0:ℝ) 1) (he : ratioAt p q c d t = d/c)
    (f : Feasible q A B U V) (hm : mixture p c d A B U V = profileAt p q c d t) :
    t = (c*U)^p / ((c*U)^p+(d*V)^p) := by
  obtain ⟨s,hs,hR,hF⟩ := overlap_bound hpq w f
  rw [hm] at hF
  by_contra h
  exact (peak_strict hpq w ht he ⟨hs.1.le,hs.2.le⟩ (by rwa [hR,ne_comm])).not_ge hF

theorem height_ratio (hpq : p.HolderConjugate q) (w : Arc p c d)
    (ht : t ∈ Ioo (0:ℝ) 1) (he : ratioAt p q c d t = d/c)
    (f : Feasible q A B U V) (hm : mixture p c d A B U V = profileAt p q c d t) :
    U^p / V^p = (t*d^p) / ((1-t)*c^p) := by
  have hh := peak_forced hpq w ht he f hm
  have hc := w.1
  have hd := w.2.1
  have hu := f.first
  have hv := f.second
  rw [Real.mul_rpow hc.le hu.le, Real.mul_rpow hd.le hv.le,
    eq_div_iff (by positivity)] at hh
  rw [div_eq_div_iff (by positivity) (mul_pos (sub_pos.mpr ht.2)
    (Real.rpow_pos_of_pos hc _)).ne']
  linarith only [hh]

end TwoIndicators
