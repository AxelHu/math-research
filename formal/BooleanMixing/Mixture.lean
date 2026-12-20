import BooleanMixing.Curvature

/-! All probability mixtures of the polynomial densities have the same
real, simple interlacing property, even if some mixing weights vanish. -/

noncomputable section
namespace BooleanMixing

open Set

/-- The m-th term uses the normalized polynomial of degree 2(m+1). -/
def mixture (a : ℕ → ℝ) (x : ℝ) := ∑' m, a m * arch (2*m) x

def part (a : ℕ → ℝ) (p : ℕ × ℕ) := a p.1 * cosWeight (2*p.1) p.2

def mixedWeight (a : ℕ → ℝ) (i : ℕ) := ∑' m, part a (m,i)

theorem part_nonneg {a : ℕ → ℝ} (ha : ∀ m, 0 ≤ a m) : 0 ≤ part a :=
  fun _ => mul_nonneg (ha _) (cosWeight_pos _ _).le

theorem part_sum (a : ℕ → ℝ) (m : ℕ) :
    HasSum (fun i => part a (m,i)) (a m) := by
  simpa only [part, mul_one] using (cosWeight_mass (2*m)).mul_left (a m)

theorem part_summable {a : ℕ → ℝ} (ha : ∀ m, 0 ≤ a m) (ht : HasSum a 1) :
    Summable (part a) := by
  refine (summable_prod_of_nonneg (part_nonneg ha)).mpr ⟨fun m => (part_sum a m).summable, ?_⟩
  have e (m : ℕ) := (part_sum a m).tsum_eq
  simp_rw [e]
  exact ht.summable

theorem mixedWeight_pos {a : ℕ → ℝ} (ha : ∀ m, 0 ≤ a m) (ht : HasSum a 1) (i : ℕ) :
    0 < mixedWeight a i := by
  have he : ∃ m, 0 < a m := by
    by_contra! h
    have hz : a = (fun _ => 0) := funext fun m => le_antisymm (h m) (ha m)
    rw [hz] at ht
    exact one_ne_zero (ht.unique hasSum_zero)
  obtain ⟨m,hm⟩ := he
  have hs : Summable (fun m => part a (m,i)) :=
    (part_summable ha ht).prod_symm.prod_factor i
  exact hs.tsum_pos (fun m => part_nonneg ha (m,i)) m (mul_pos hm (cosWeight_pos _ _))

theorem mixedWeight_mass {a : ℕ → ℝ} (ha : ∀ m, 0 ≤ a m) (ht : HasSum a 1) :
    HasSum (mixedWeight a) 1 := by
  have h := part_summable ha ht
  apply h.prod_symm.prod.hasSum_iff.mpr
  change ∑' i, ∑' m, part a (m,i) = 1
  have h' : Summable (Function.uncurry (fun (m i : ℕ) => part a (m,i))) := h
  rw [h'.tsum_comm]
  have e (m : ℕ) := (part_sum a m).tsum_eq
  simp_rw [e, ht.tsum_eq]

theorem mixture_cosine {a : ℕ → ℝ} (ha : ∀ m, 0 ≤ a m) (ht : HasSum a 1)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    HasSum (fun i => mixedWeight a i * wave i x) (mixture a x) := by
  have h := part_summable ha ht
  let F := fun (m i : ℕ) => part a (m,i) * wave i x
  have hs : Summable (Function.uncurry F) := by
    apply Summable.of_norm_bounded (h.mul_right 2)
    rintro ⟨m,i⟩
    dsimp only [F, Function.uncurry]
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (part_nonneg ha (m,i))]
    exact mul_le_mul_of_nonneg_left (wave_bound i x) (part_nonneg ha (m,i))
  have hi (i : ℕ) : mixedWeight a i * wave i x = ∑' m, F m i :=
    ((h.prod_symm.prod_factor i).tsum_mul_right (wave i x)).symm
  have hm (m : ℕ) : ∑' i, F m i = a m * arch (2*m) x := by
    simpa only [F, part, mul_assoc] using ((arch_cosine m hx).mul_left (a m)).tsum_eq
  have hs' : Summable (fun i => ∑' m, F m i) := hs.prod_symm.prod
  simp_rw [hi]
  apply hs'.hasSum_iff.mpr
  rw [hs.tsum_comm]
  simp_rw [hm]
  rfl

theorem mixture_fourier {a : ℕ → ℝ} (ha : ∀ m, 0 ≤ a m) (ht : HasSum a 1) :
    fourier (mixture a) = fourier (density (mixedWeight a)) := by
  funext z
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  intro x hx
  simp only [density, (mixture_cosine ha ht hx).tsum_eq]

theorem mixture_zeros {a : ℕ → ℝ} (ha : ∀ m, 0 ≤ a m) (ht : HasSum a 1) :
    ∃ ξ : ℕ → ℝ, (∀ n, frequency n < ξ n ∧ ξ n < frequency (n+1)) ∧
      (∀ z : ℂ, fourier (mixture a) z = 0 ↔ ∃ n, z = (ξ n : ℂ) ∨ z = -(ξ n : ℂ)) ∧
      ∀ z : ℂ, fourier (mixture a) z = 0 → deriv (fourier (mixture a)) z ≠ 0 := by
  rw [mixture_fourier ha ht]
  exact fourier_zeros (mixedWeight_pos ha ht) (mixedWeight_mass ha ht)

end BooleanMixing
