import TwoStrips.Radical

/-!
# Integer kernel vectors for the initial Hankel block
-/

open Polynomial Matrix
open scoped Polynomial Matrix

namespace TwoStrips
noncomputable section

variable {r D k : ℕ} {x : ℕ → ℝ} {U : ℤ} {z : ℝ} {p : ℤ[X]}

theorem Represents.all_denominators (h : Represents U z x) (hd : IntegralReal (D*z))
    (i : ℕ) : IntegralReal (D*x i) := by
  obtain ⟨b,hb⟩ := h i
  obtain ⟨c,hc⟩ := hd
  refine ⟨(D : ℤ)*b + U^i*c, ?_⟩
  push_cast
  rw [← hb, ← hc]
  ring

theorem integer_null_vector (hD : 0 < D) (hd : ∀ i : ℕ, IntegralReal (D*x i))
    (hs : (headBlock r x).det = 0) :
    ∃ v : Fin r → ℤ, v ≠ 0 ∧ ∀ i < r, ∑ j : Fin r, x (i+j.val)*(v j : ℝ) = 0 := by
  unfold IntegralReal at hd
  choose y hy using hd
  let H : Matrix (Fin r) (Fin r) ℤ := Matrix.of fun i j => y (i.val+j.val)
  have he : (Int.castRingHom ℝ).mapMatrix H = (D : ℝ) • headBlock r x := by
    ext i j
    exact (hy _).symm
  have hz : H.det = 0 := by
    apply Int.cast_injective (α := ℝ)
    change (Int.castRingHom ℝ) H.det = _
    rw [RingHom.map_det, he, Matrix.det_smul, hs, mul_zero, Int.cast_zero]
  obtain ⟨v, hv, heq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  refine ⟨v, hv, ?_⟩
  intro i hi
  have h : ∑ j : Fin r, y (i+j.val)*v j = 0 := congrFun heq ⟨i,hi⟩
  have h' := congrArg (fun n : ℤ => (n : ℝ)) h
  dsimp only at h'
  push_cast at h'
  apply mul_left_cancel₀ (by positivity : (D : ℝ) ≠ 0)
  rw [mul_zero, Finset.mul_sum]
  simpa only [← hy, mul_assoc] using h'

def nullPoly (v : Fin r → ℤ) : ℤ[X] :=
  ∑ i : Fin r, C (v i) * X ^ i.val

theorem nullPoly_coeff (v : Fin r → ℤ) (j : Fin r) : (nullPoly v).coeff j.val = v j := by
  unfold nullPoly
  rw [finset_sum_coeff, Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    simp [hne.symm]
  · simp

theorem short_kernel (hr : 0 < r) (hD : 0 < D) (hd : ∀ i : ℕ, IntegralReal (D*x i))
    (hs : (headBlock r x).det = 0) :
    ∃ f : ℤ[X], f ≠ 0 ∧ f.natDegree < r ∧ Annihilates r x f := by
  obtain ⟨v, hv, he⟩ := integer_null_vector hD hd hs
  have hf : nullPoly v ≠ 0 := by
    intro hf
    apply hv
    funext j
    rw [← nullPoly_coeff v j, hf, coeff_zero, Pi.zero_apply]
  have hdeg : (nullPoly v).natDegree < r := by
    have hle : (nullPoly v).natDegree ≤ r-1 := by
      apply natDegree_sum_le_of_forall_le
      intro i _
      exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
    omega
  refine ⟨_, hf, hdeg, ?_⟩
  intro n hn
  unfold moment
  rw [Finset.sum_range_succ, coeff_eq_zero_of_natDegree_lt hdeg,
    Int.cast_zero, mul_zero, add_zero, ← Fin.sum_univ_eq_sum_range]
  simp only [nullPoly_coeff]
  exact he n hn

theorem Represents.factor_relation (h : Represents U z x) (hr : 0 < r)
    (hdeg : p.natDegree ≤ r) (hp : Annihilates r x p) :
    IntegralReal (((p.eval U : ℤ) : ℝ) * z) := by
  obtain ⟨b, hb⟩ := h.residue hdeg 0
  have h₀ := hp 0 hr
  unfold moment at h₀
  rw [h₀, pow_zero, one_mul, zero_sub] at hb
  exact ⟨-b, by rw [Int.cast_neg, ← hb, neg_neg]⟩

theorem Represents.horizontal_head (h : Represents U z x)
    (hr : 0 < r) (hk : 0 < k) (hD : 0 < D) (hd : IntegralReal (D*z))
    (hp : p.IsPrimitive) (hdeg : p.natDegree = r) (hrec : Recurs r k x p.coeff)
    (hmin : ∀ g : ℤ[X], g.IsPrimitive → g.natDegree < r → g ∣ p →
      IntegralReal (((g.eval U : ℤ) : ℝ) * z) → False) :
    (headBlock r x).det ≠ 0 := by
  intro hs
  obtain ⟨f,hf,hfd,hann⟩ := short_kernel hr hD (h.all_denominators hd) hs
  have hp' : Annihilates r x p := fun n hn => hrec n (by omega)
  obtain ⟨g,hg,hgd,hdiv,hann'⟩ := proper_annihilator hp' hp.ne_zero hdeg hann hf hfd
  exact hmin g hg hgd hdiv (h.factor_relation hr hgd.le hann')

end
end TwoStrips
