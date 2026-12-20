import TwoIndicators

/-! Independent statement checks after the library build.
The profile is expressed in terms of the two actual weights l, r.
No proof module imports this file. -/

open Set TwoIndicators

variable {p q c d l r A B U V : ℝ}

#print Data
#print score
#print disjointCost
#print mixture
#print profileAt
#print profile
#print ratioAt
#print ratio
#check disjoint_maximum
#check cost_identity
#check mixture_identity
#check realize
#check equal_model
#check optimal_model
#check height_conversion
#check uniform_value
#check equal_cost_forced
#check strict_improvement

example (hpq : p.HolderConjugate q) (hl : 0 < l) (hr : 0 < r) (hs : l+r = 1) :
    IsGreatest {v | ∃ a b u : ℝ, Data q a b u u ∧
      v = (mixture p (l^p⁻¹) (r^p⁻¹) a b u u ^ q /
        disjointCost q a b u u)^((q-1)⁻¹)} (1+(l^p⁻¹+r^p⁻¹-1)^p) :=
  raw_equal_maximum hpq (weights_arc hpq.pos hl hr hs)

example (hpq : p.HolderConjugate q) (w : Arc p c d) :
    ∃ t ∈ Ioo (0:ℝ) 1, ratioAt p q c d t = d/c ∧
      StrictMonoOn (profileAt p q c d) (Icc 0 t) ∧
      StrictAntiOn (profileAt p q c d) (Icc t 1) ∧
      IsGreatest {v | ∃ a b u v' : ℝ, Data q a b u v' ∧
        v = (mixture p c d a b u v' ^ q / disjointCost q a b u v')^((q-1)⁻¹)}
          ((profileAt p q c d t)^p) := by
  obtain ⟨t,ht,_,he⟩ := profile_peak hpq w
  obtain ⟨hl,hr⟩ := profile_unimodal hpq w ht he
  exact ⟨t,ht,he,hl,hr,raw_arbitrary_maximum hpq w ht he⟩

example (hpq : p.HolderConjugate q) (hl : 0 < l) (hr : 0 < r) (hs : l+r = 1)
    (hlt : r < l) :
    let a := l^p⁻¹
    let b := r^p⁻¹
    ∃ t ∈ Ioo (0:ℝ) 1, ratioAt p q a b t = b/a ∧
      1/2 < t ∧ t < l ∧ 1+(a+b-1)^p < (profileAt p q a b t)^p ∧
      (∃ A B U V : ℝ, Feasible q A B U V ∧ mixture p a b A B U V = profileAt p q a b t) ∧
      (∀ A B U V : ℝ, Feasible q A B U V → mixture p a b A B U V = profileAt p q a b t →
        U^p/V^p = t*r/((1-t)*l) ∧ 1 < V^p/U^p ∧ V^p/U^p < l/r) := by
  have w := weights_arc hpq.pos hl hr hs
  have hdc := Real.rpow_lt_rpow hr.le hlt (inv_pos.mpr hpq.pos)
  obtain ⟨t,ht,_,he⟩ := profile_peak hpq w
  obtain ⟨h₀,h₁⟩ := peak_location hpq w hdc ht he
  obtain ⟨a,b,u,v,f,_,_,hm⟩ := peak_attains hpq w ht he
  rw [Real.rpow_inv_rpow hl.le hpq.ne_zero] at h₁
  refine ⟨t,ht,he,h₀,h₁,strict_gain hpq w hdc ht he,⟨a,b,u,v,f,hm⟩,?_⟩
  intro A B U V hf h
  have hratio := height_ratio hpq w ht he hf h
  have hcost := cost_interval hpq w hdc ht he hf h
  rw [Real.rpow_inv_rpow hl.le hpq.ne_zero,Real.rpow_inv_rpow hr.le hpq.ne_zero]
    at hratio hcost
  exact ⟨hratio,hcost⟩

example (hpq : p.HolderConjugate q) (w : Arc p c c) :
    IsGreatest {v | ∃ a b u z : ℝ, Data q a b u z ∧ v = score p q c c a b u z}
      (1+(c+c-1)^p) := by
  rw [← uniform_value hpq w]
  exact raw_arbitrary_maximum hpq w (by constructor <;> norm_num) (center_uniform hpq w)

section Measures

open MeasureTheory

#print rootNumerator
#print assignments
#print testedScore
#print probabilityScores
#check split_numerator
#check split_masses
#check assignment_maximum
#check disjoint_supremum
#check optimal_rescale
#check probability_coordinates
#check probability_witness
#check measurable_height

example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {T W : Set Ω} {h g t : ℝ} (hpq : p.HolderConjugate q)
    (hl : 0 < l) (hr : 0 < r) (hs : l+r=1)
    (hh : 0 < h) (hg : 0 < g) (hT : MeasurableSet T) (hW : MeasurableSet W)
    (hD : 0 < sSup (assignments μ q h g T W))
    (ht : t ∈ Ioo (0:ℝ) 1) (he : ratioAt p q (l^p⁻¹) (r^p⁻¹) t = r^p⁻¹ / l^p⁻¹) :
    ((∫ ω, (l * T.indicator (fun _ => h) ω + r * W.indicator (fun _ => g) ω)^p⁻¹ ∂μ)^q /
       sSup {v | ∃ E F : Set Ω, MeasurableSet E ∧ MeasurableSet F ∧ E ⊆ T ∧ F ⊆ W ∧
         Disjoint E F ∧ v = h^(q-1) * (μ.real E)^q + g^(q-1) * (μ.real F)^q})^((q-1)⁻¹)
         ≤ (profileAt p q (l^p⁻¹) (r^p⁻¹) t)^p :=
  measurable_upper μ hpq hl hr hs hh hg hT hW hD ht he

example (hpq : p.HolderConjugate q) (hl : 0 < l) (hr : 0 < r) (hs : l+r=1) :
    IsGreatest (probabilityScores p q l r Eq) (1+(l^p⁻¹+r^p⁻¹-1)^p) ∧
    ∃ t ∈ Ioo (0:ℝ) 1,
      IsGreatest (probabilityScores p q l r (fun _ _ => True))
        ((profileAt p q (l^p⁻¹) (r^p⁻¹) t)^p) ∧
      StrictMonoOn (profileAt p q (l^p⁻¹) (r^p⁻¹)) (Icc 0 t) ∧
      StrictAntiOn (profileAt p q (l^p⁻¹) (r^p⁻¹)) (Icc t 1) := by
  have w := weights_arc hpq.pos hl hr hs
  obtain ⟨t,ht,_,he⟩ := profile_peak hpq w
  exact ⟨probability_equal_maximum hpq hl hr hs,t,ht,probability_maximum hpq hl hr hs ht he,
    profile_unimodal hpq w ht he⟩

end Measures
