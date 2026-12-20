import MobiusOverlaps.Dimension

/-! Count actual half-open dyadic cells in all four coordinates.
Only the first label can vary on the attractor. -/

noncomputable section
open Set Real Metric
open scoped Classical
namespace MobiusOverlaps.Example

def depth (k : ℕ) : ℕ := ⌈k*(exponent:ℝ)⌉₊

theorem depth_bound (k : ℕ) : (depth k : ℝ) ≤ k*(exponent:ℝ)+1 :=
  (Nat.ceil_lt_add_one (by positivity : 0 ≤ k*(exponent:ℝ))).le

theorem fit (k : ℕ) : (2 : ℝ)^k * (1/9 : ℝ)^(depth k) ≤ 1 := by
  rw [←log_le_log_iff (by positivity) zero_lt_one,log_mul (by positivity) (by positivity),
    log_pow,log_pow,one_div,log_inv,log_one]
  have h := Nat.le_ceil (k*(exponent:ℝ))
  change (k:ℝ) * (log 2 / log 9) ≤ (depth k:ℝ) at h
  rw [←mul_div_assoc,div_le_iff₀ log_nine_pos] at h
  linarith

abbrev Cell := Fin 4 → ℤ

def grid (k : ℕ) (x : Space) : Cell := fun i => ⌊(2:ℝ)^k * x i⌋

def horizontal (a : ℤ) : Cell := ![a,0,0,0]

theorem grid_axis (k : ℕ) {z : Space} (hz : z ∈ compactSet) :
    grid k z = horizontal (grid k z 0) := by
  obtain ⟨x,hx,rfl⟩ := hz
  rw [on_axis hx]
  ext i
  fin_cases i
  · rfl
  all_goals
    change ⌊(2:ℝ)^k * 0⌋ = 0
    simp

theorem grid_distance (k : ℕ) (x y : Space) :
    |(2 : ℝ)^k * x 0 - (2:ℝ)^k * y 0| ≤ 2^k * dist x y := by
  rw [←mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)^k)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [←sq_le_sq₀ (abs_nonneg _) dist_nonneg,sq_abs]
  have t := first_le (chart.symm x-chart.symm y)
  rw [←chart_dist,chart.apply_symm_apply,chart.apply_symm_apply] at t
  exact t

def anchor (k : ℕ) (u : Bits (depth k)) : ℤ :=
  grid k (transform (representative u) (chart 0)) 0

def candidates (k : ℕ) :=
  (Finset.univ.biUnion fun u : Bits (depth k) =>
    Finset.Icc (anchor k u - 2) (anchor k u + 2)).image horizontal

theorem floor_bounds {a b : ℝ} (h : |a-b| ≤ 2) :
    ⌊a⌋ ∈ Finset.Icc (⌊b⌋-2) (⌊b⌋+2) := by
  obtain ⟨u,v⟩ := abs_le.mp h
  rw [Finset.mem_Icc]
  constructor
  · exact Int.le_floor.mpr (by push_cast; linarith [Int.floor_le b])
  · rw [←Int.lt_add_one_iff,Int.floor_lt]
    push_cast
    linarith [Int.lt_floor_add_one b]

theorem candidates_cover (k : ℕ) : grid k '' compactSet ⊆ ↑(candidates k) := by
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨u,hu⟩ := mem_iUnion.mp (piece_cover (depth k) hx)
  let y := transform (representative u) (chart 0)
  have hy : y ∈ piece (depth k) u :=
    mem_image_of_mem _ (mem_image_of_mem chart contains_zero)
  have h := (grid_distance k x y).trans
    (mul_le_mul_of_nonneg_left (piece_dist _ _ hu hy) (by positivity))
  rw [←mul_assoc] at h
  refine Finset.mem_image.mpr ⟨grid k x 0,?_,(grid_axis k hx).symm⟩
  exact Finset.mem_biUnion.mpr ⟨u,Finset.mem_univ _,floor_bounds (h.trans (by linarith [fit k]))⟩

theorem cell_count (k : ℕ) : (grid k '' compactSet).ncard ≤ 5 * 2^(depth k) := by
  refine (ncard_le_ncard (candidates_cover k)).trans ?_
  rw [Set.ncard_coe_finset]
  refine Finset.card_image_le.trans (Finset.card_biUnion_le.trans ?_)
  have e (a : ℤ) : (Finset.Icc (a-2) (a+2)).card = 5 := by rw [Int.card_Icc]; omega
  simp only [e,Finset.sum_const,Finset.card_univ,bits_card,smul_eq_mul,mul_comm,le_refl]

end MobiusOverlaps.Example
