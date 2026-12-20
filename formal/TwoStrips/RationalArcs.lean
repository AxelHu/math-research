import TwoStrips.Escape

/-!
# Separated families of open arcs on the lifted circle

The centers are rational. Membership does not impose rationality on
the point being tested.
-/

namespace TwoStrips
noncomputable section

variable {d e D : ℕ} {x y α ρ : ℝ}

def PeriodicSet (s : Set ℝ) : Prop := ∀ x ∈ s, ∀ n : ℤ, x + (n : ℝ) ∈ s

def rationalArcs (d : ℕ) (α ρ : ℝ) : Set ℝ :=
  {x | ∃ y, HasOrder d y ∧ α ≤ |centered y| ∧ |x-y| < ρ}

theorem IntegralReal.add_int (n : ℤ) : IntegralReal (x+(n : ℝ)) ↔ IntegralReal x := by
  constructor
  · rintro ⟨m,hm⟩
    exact ⟨m-n, by push_cast; linarith⟩
  · rintro ⟨m,hm⟩
    exact ⟨m+n, by push_cast; linarith⟩

theorem HasOrder.add_int (h : HasOrder d x) (n : ℤ) : HasOrder d (x+(n : ℝ)) := by
  intro u
  rw [mul_add, ← Int.cast_mul, IntegralReal.add_int, h]

theorem HasOrder.unique (h : HasOrder d x) (h' : HasOrder e x) : d = e := by
  have h₁ : (e : ℤ) ∣ (d : ℤ) := (h' _).mp ((h _).mpr (dvd_refl _))
  have h₂ : (d : ℤ) ∣ (e : ℤ) := (h _).mp ((h' _).mpr (dvd_refl _))
  exact Nat.dvd_antisymm (Int.natCast_dvd_natCast.mp h₂) (Int.natCast_dvd_natCast.mp h₁)

theorem rationalArcs_periodic (d : ℕ) (α ρ : ℝ) : PeriodicSet (rationalArcs d α ρ) := by
  rintro x ⟨y,hy,hα,hρ⟩ n
  refine ⟨y+n,hy.add_int n,?_,?_⟩
  · rwa [centered_circle (y+n) y ⟨n, by ring⟩]
  · rwa [add_sub_add_right_eq_sub]

theorem rationalArcs_open (d : ℕ) (α ρ : ℝ) : IsOpen (rationalArcs d α ρ) := by
  apply Metric.isOpen_iff.mpr
  rintro x ⟨y,hy,hα,hρ⟩
  refine ⟨ρ-|x-y|,sub_pos.mpr hρ,?_⟩
  intro z hz
  have hh : |z-x| < ρ-|x-y| := by simpa only [Metric.mem_ball, Real.dist_eq] using hz
  exact ⟨y,hy,hα, by linarith [abs_sub_le z x y]⟩

theorem centered_continuity_bound (x y : ℝ) :
    |centered y| ≤ |centered x| + |x-y| := by
  have h : IntegralReal (y - (centered x + (y-x))) := ⟨round x, by unfold centered; ring⟩
  exact (abs_centered_of_residue h).trans
    ((abs_add_le _ _).trans (by rw [abs_sub_comm y x]))

theorem rationalArcs_tail (d : ℕ) (h : ρ ≤ α/2) :
    rationalArcs d α ρ ⊆ {x | α/2 ≤ |centered x|} := by
  rintro x ⟨y,hy,hα,hρ⟩
  change α/2 ≤ |centered x|
  linarith [centered_continuity_bound x y]

theorem order_separation (hd : 0 < d) (he : 0 < e)
    (hx : HasOrder d x) (hy : HasOrder e y)
    (h : (d : ℝ)*e*|x-y| < 1) : x = y := by
  have hd₁ := (hx ((d : ℤ)*e)).mpr (dvd_mul_right _ _)
  have hd₂ := (hy ((d : ℤ)*e)).mpr (dvd_mul_left _ _)
  obtain ⟨u,hu⟩ := hd₁
  obtain ⟨v,hv⟩ := hd₂
  have hi : IntegralReal ((d : ℝ)*e*(x-y)) :=
    ⟨u-v, by rw [Int.cast_sub, ← hu, ← hv]; push_cast; ring⟩
  have hh : |(d : ℝ)*e*(x-y)| < 1 := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < (d : ℝ)*e)]
    exact h
  exact sub_eq_zero.mp ((mul_eq_zero.mp (hi.eq_zero hh)).resolve_left (by positivity))

theorem arcs_disjoint {s : Finset ℕ} (hs : ∀ d ∈ s, 0 < d ∧ d ≤ D)
    (hsep : 2*ρ*(D : ℝ)^2 ≤ 1) (α : ℝ) :
    (s : Set ℕ).PairwiseDisjoint (fun d => rationalArcs d α ρ) := by
  apply Set.pairwiseDisjoint_iff.mpr
  rintro d hd e he ⟨x,⟨y,hy,_,hxy⟩,z,hz,_,hxz⟩
  obtain ⟨hd₀,hd'⟩ := hs d hd
  obtain ⟨he₀,he'⟩ := hs e he
  have h₁ : (d : ℝ)*e ≤ (D : ℝ)^2 := by rw [sq]; gcongr
  have h₂ : |y-z| < 2*ρ := by
    rw [abs_sub_comm] at hxy
    linarith [abs_sub_le y x z]
  have h₃ : (d : ℝ)*e*|y-z| < 1 := by
    have ht := mul_lt_mul_of_pos_left h₂ (by positivity : 0 < (d : ℝ)*e)
    linarith [mul_le_mul_of_nonneg_right h₁
      (le_trans (abs_nonneg (y-z)) h₂.le)]
  have heq := order_separation hd₀ he₀ hy hz h₃
  subst z
  exact hy.unique hz

end
end TwoStrips
