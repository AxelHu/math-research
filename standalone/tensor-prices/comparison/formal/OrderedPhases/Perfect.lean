module

public import OrderedPhases.Power

@[expose] public section

/-!
# The perfect-value endpoint and repetition

Full support and a nonempty player set suffice for the equivalence
between perfect one-input value and exact circle factorization.
The exponential alternative is then a direct consequence of a
uniform power bound.
-/

noncomputable section

namespace OrderedPhases.Power

open scoped ComplexConjugate

variable {X J D : Type} [Fintype X] (μ : Law X)

theorem constant_mean (hμ : ∀ x, 0 < μ.mass x) (f : X → ℂ) (h : ∀ x, ‖f x‖ ≤ 1)
    (z : ℂ) (hz : ‖z‖ = 1) (he : ∑ x, (μ.mass x : ℂ) * f x = z) : ∀ x, f x = z := by
  have hv (x : X) : (f x * conj z).re ≤ 1 := by
    exact (Complex.re_le_norm _).trans (by rw [norm_mul,Complex.norm_conj,hz,mul_one]; exact h x)
  have hs : ∑ x, μ.mass x * (f x * conj z).re = 1 := by
    have hc := congrArg Complex.re (congrArg (fun a => a * conj z) he)
    simp only [Finset.sum_mul,mul_assoc,Complex.re_sum,Complex.mul_conj',hz,
      Complex.ofReal_one,one_pow,Complex.one_re] at hc
    simpa only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using hc
  have hd : ∑ x, μ.mass x * (1 - (f x * conj z).re) = 0 := by
    simp_rw [mul_sub,mul_one]
    rw [Finset.sum_sub_distrib,μ.total,hs,sub_self]
  intro x
  have hh := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ =>
    mul_nonneg (μ.nonneg y) (sub_nonneg.mpr (hv y)))).mp hd x (Finset.mem_univ x)
  have h₁ := (mul_eq_zero.mp hh).resolve_left (hμ x).ne'
  have h₂ : ‖f x - z‖ ^ 2 ≤ 0 := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_sub,Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq,hz]
    nlinarith [h x,norm_nonneg (f x)]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h₂ (sq_nonneg _))))

def unitize (z : ℂ) : Circle :=
  if h : ‖z‖ = 1 then
    ⟨z,by change dist z 0 = 1; rw [dist_zero_right,h]⟩
  else 1

theorem unitize_of_norm {z : ℂ} (h : ‖z‖ = 1) : (unitize z : ℂ) = z := by
  simp [unitize,h]

variable [Fintype J] [Nonempty J] [Finite D] (L : J → X → D) (q : X → Circle)

theorem perfect_iff (hμ : ∀ x, 0 < μ.mass x) :
    value L μ q = 1 ↔ Factors L q := by
  classical
  refine ⟨fun h => ?_,local_value L μ q⟩
  obtain ⟨f,hf⟩ := attained L μ q
  let z := payoff L μ q f
  have hz : ‖z‖ = 1 := hf.trans h
  let g (x : X) := (q x : ℂ) * ∏ j, (f j (L j x)).val
  have hg (x : X) : ‖g x‖ ≤ 1 := by
    unfold g
    rw [norm_mul,Circle.norm_coe,one_mul,norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j _ => (f j _).property)
  have he : ∀ x, g x = z :=
    constant_mean μ hμ g hg z hz (by simp only [z,payoff,g,mul_assoc])
  have hu (x : X) (j : J) : ‖(f j (L j x)).val‖ = 1 := by
    have hh : ‖g x‖ = 1 := (congrArg norm (he x)).trans hz
    unfold g at hh
    rw [norm_mul,Circle.norm_coe,one_mul,norm_prod,← Finset.mul_prod_erase _ _
      (Finset.mem_univ j)] at hh
    refine le_antisymm (f j _).property (hh.ge.trans ?_)
    exact mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀
      (fun _ _ => norm_nonneg _) (fun k _ => (f k _).property))
  let v (j : J) (d : D) := unitize (f j d).val
  have hv (x : X) : q x * ∏ j, v j (L j x) = unitize z := by
    apply Circle.ext
    have ha : ((∏ j, v j (L j x) : Circle) : ℂ) = ∏ j, (f j (L j x)).val := by
      change Circle.coeHom _ = _
      rw [map_prod]
      exact Finset.prod_congr rfl (fun j _ => unitize_of_norm (hu x j))
    rw [Circle.coe_mul,ha,unitize_of_norm hz]
    exact he x
  obtain ⟨j₀⟩ := ‹Nonempty J›
  refine ⟨fun j d => (if j = j₀ then unitize z else 1) * (v j d)⁻¹,fun x => ?_⟩
  simp only [Finset.prod_mul_distrib,Fintype.prod_ite_eq',Finset.prod_inv_distrib]
  rw [← hv x,mul_inv_cancel_right]

theorem decay {τ : ℝ} (hu : Uniform L τ) (ht : 0 < τ) (hm : ∀ x, τ ≤ μ.mass x)
    (hn : ¬ Factors L q) :
    ∃ b : ℝ, 0 ≤ b ∧ b < 1 ∧ ∀ n : ℕ,
      joint L (fun _ : Fin n => μ) (fun _ => q) ≤ b ^ n := by
  obtain ⟨θ,hθ,_,hh⟩ := hu
  have hv := value_nonneg L μ q
  have hb := lt_of_le_of_ne (value_le L μ q)
    (mt (perfect_iff μ L q (fun x => ht.trans_le (hm x))).mp hn)
  refine ⟨value L μ q ^ θ,Real.rpow_nonneg hv _,Real.rpow_lt_one hv hb hθ,fun n => ?_⟩
  have he := (hh (Fin n) (fun _ => μ) (fun _ => q) (fun _ => hm)).2
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at he
  rw [← Real.rpow_mul_natCast hv,mul_comm,Real.rpow_natCast_mul hv]
  exact he

end OrderedPhases.Power
