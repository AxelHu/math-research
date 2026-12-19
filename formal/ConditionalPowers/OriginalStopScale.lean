import ConditionalPowers.PhysicalSimilarityCriterion
import ConditionalPowers.OriginalRationalWindows
import Mathlib.Tactic
noncomputable section
open Set Real
namespace ConditionalPowers.OriginalStopScale
open CylinderGain
/-- The physical Fourier scale in the raw matrix band is exactly the
one in the Taylor cylinder, not just comparable to it. -/
theorem identity (j:ℕ) (u:ℝ) :
    let A:ℝ:=2^j
    let h:=exp (-(time j u))
    let M:=A^(u/2)
    A*h=M^2 ∧ A*h^2=A^(-(1-2*u)):=by
  intro A h M
  have hA:0<A:=by dsimp [A];positivity
  have logA:log A=(j:ℝ)*log 2:=Real.log_pow ..
  have eh:h=A^(u-1):=by rw [Real.rpow_def_of_pos hA];dsimp only [h];apply congrArg exp;change -((1-u)*((j:ℝ)*log 2))=log A*(u-1);rw [logA];ring
  rw [eh]
  have e (v:ℝ):(A^v)^2=A^(v*2):=by rw [←Real.rpow_natCast,←Real.rpow_mul hA.le];norm_num
  change A*A^(u-1)=(A^(u/2))^2 ∧ A*(A^(u-1))^2=A^(-(1-2*u))
  rw [e,e]
  constructor
  · calc
      _=A^((1:ℝ)+(u-1)):=by rw [Real.rpow_add hA,Real.rpow_one]
      _=_:=by congr 1;ring
  · calc
      _=A^((1:ℝ)+(u-1)*2):=by rw [Real.rpow_add hA,Real.rpow_one]
      _=_:=by congr 1;ring
/-- One outer power simultaneously pays the residual Frostman mass,
the raw physical gain and the Taylor remainder, for all windows in
the finite list. -/
theorem budget {L:ℕ} [Nonempty (Fin L)] (u:Fin L→ℝ) (hu:∀ i,0<u i ∧ u i<1/2)
    (v c₀ c₁:ℝ) (hv:0<v) (hc₀:0<c₀) (hc₁:0<c₁):
    ∃ c:ℝ,0<c ∧ ∀ A:ℝ,1≤A → (A^v)^(-c₀)≤A^(-c) ∧ ∀ i,
      (A^(u i/2))^(-c₁)≤A^(-c) ∧ A^(-(1-2*u i))≤A^(-c):=by
  let f:=fun i=>min ((u i/2)*c₁) (1-2*u i)
  obtain ⟨m,_,hm⟩:=Finset.exists_min_image (Finset.univ:Finset (Fin L)) f Finset.univ_nonempty
  let c:=min (v*c₀) (f m)
  have hpos:0<f m:=lt_min (mul_pos (half_pos (hu m).1) hc₁) (by linarith [(hu m).2])
  refine ⟨c,lt_min (mul_pos hv hc₀) hpos,?_⟩;intro A hA
  rw [←Real.rpow_mul (zero_le_one.trans hA),mul_neg]
  refine ⟨Real.rpow_le_rpow_of_exponent_le hA (neg_le_neg (min_le_left ..)),?_⟩;intro i
  have h:c≤f i:=(min_le_right ..).trans (hm i (Finset.mem_univ _))
  rw [←Real.rpow_mul (zero_le_one.trans hA),mul_neg]
  exact ⟨Real.rpow_le_rpow_of_exponent_le hA (neg_le_neg (h.trans (min_le_left ..))),
    Real.rpow_le_rpow_of_exponent_le hA (neg_le_neg (h.trans (min_le_right ..)))⟩
#print axioms identity
#print axioms budget
end ConditionalPowers.OriginalStopScale
