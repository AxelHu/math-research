import EntropySlopes.PairLaw

/-!
# Near coincidences of actual sums

For a collision to within one dyadic mesh, the two label sums differ
by at most two in each coordinate. The strict endpoint in the floor
inequality is used on both sides.
-/

open Finset MeasureTheory

noncomputable section

namespace EntropySlopes

theorem four_floors (a b c d : ℝ) (h : |a+b-(c+d)| ≤ 1) :
    ⌊a⌋ + ⌊b⌋ - (⌊c⌋ + ⌊d⌋) ∈ Set.Icc (-2:ℤ) 2 := by
  obtain ⟨hl,hu⟩ := abs_le.mp h
  have hx : (-3:ℤ) < ⌊a⌋ + ⌊b⌋ - (⌊c⌋ + ⌊d⌋) := by
    apply Int.cast_lt (R := ℝ) |>.mp
    push_cast
    linarith only [hl,Int.lt_floor_add_one a,Int.lt_floor_add_one b,
      Int.floor_le c,Int.floor_le d]
  have hy : ⌊a⌋ + ⌊b⌋ - (⌊c⌋ + ⌊d⌋) < (3:ℤ) := by
    apply Int.cast_lt (R := ℝ) |>.mp
    push_cast
    linarith only [hu,Int.lt_floor_add_one c,Int.lt_floor_add_one d,
      Int.floor_le a,Int.floor_le b]
  exact ⟨by omega, by omega⟩

namespace Observation

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (X : Observation Ω d)

/-- Sup norm of the difference of the two actual sums. -/
def radius (p : (Ω × Ω) × (Ω × Ω)) :=
  ‖X.val p.1.1 + X.val p.1.2 - (X.val p.2.1 + X.val p.2.2)‖

def labelSum (n : ℕ) (p : Ω × Ω) := dyad X.val n p.1 + dyad X.val n p.2

def shifts (d : ℕ) := Icc (fun _ : Fin d => (-2:ℤ)) (fun _ => 2)

theorem shifts_card (d : ℕ) : (shifts d).card = 5^d := by
  simp [shifts,Pi.card_Icc,Int.card_Icc]

theorem shift_mem (n : ℕ) {p : (Ω × Ω) × (Ω × Ω)}
    (h : 2^n * X.radius p ≤ 1) :
    X.labelSum n p.1 - X.labelSum n p.2 ∈ shifts d := by
  have hc (i : Fin d) :
      (X.labelSum n p.1 - X.labelSum n p.2) i ∈ Set.Icc (-2:ℤ) 2 := by
    apply four_floors
    rw [← mul_add,← mul_add,← mul_sub,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^n)]
    apply le_trans _ h
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← Real.norm_eq_abs]
    exact norm_le_pi_norm (X.val p.1.1 + X.val p.1.2 - (X.val p.2.1 + X.val p.2.2)) i
  exact mem_Icc.mpr ⟨fun i => (hc i).1,fun i => (hc i).2⟩

variable (μ : Measure Ω) [IsFiniteMeasure μ]

theorem labelSum_law (n : ℕ) (z : Fin d → ℤ) :
    (μ.prod μ).real {p | X.labelSum n p = z} =
      conv (X.occupied n) (X.frequency μ n) (X.frequency μ n) z :=
  sum_law μ (f := dyad X.val n) (U := X.occupied n)
    (fun x => X.mem_occupied.mpr ⟨x,rfl⟩)
    (fun _ => measurableSet_eq_fun (X.measurable_dyad n) measurable_const) z

theorem shift_mass (n : ℕ) (z : Fin d → ℤ) :
    ((μ.prod μ).prod (μ.prod μ)).real {p : (Ω × Ω) × (Ω × Ω) |
      X.labelSum n p.1 - X.labelSum n p.2 = z} ≤
        energy (X.occupied n) (X.frequency μ n) := by
  have hm (p : Ω × Ω) : X.labelSum n p ∈ sums (X.occupied n) :=
    mem_image.mpr ⟨(dyad X.val n p.1,dyad X.val n p.2),
      mem_product.mpr ⟨X.mem_occupied.mpr ⟨p.1,rfl⟩,X.mem_occupied.mpr ⟨p.2,rfl⟩⟩,rfl⟩
  apply (displacement_le (μ.prod μ) hm z).trans_eq
  simp only [energy,X.labelSum_law]

/-- Probability for probability inputs, with no normalization for a
general finite input measure. -/
def nearMass (n : ℕ) :=
  ((μ.prod μ).prod (μ.prod μ)).real {p | (2:ℝ)^n * X.radius p ≤ 1}

theorem near_bound (n : ℕ) : X.nearMass μ n ≤
    (5:ℝ)^d * energy (X.occupied n) (X.frequency μ n) := by
  let e (z : Fin d → ℤ) := {p : (Ω × Ω) × (Ω × Ω) |
    X.labelSum n p.1 - X.labelSum n p.2 = z}
  have he : {p | 2^n * X.radius p ≤ 1} ⊆ ⋃ z ∈ shifts d, e z :=
    fun _ hp => Set.mem_iUnion₂.mpr ⟨_,X.shift_mem n hp,rfl⟩
  apply (measureReal_mono he (measure_ne_top ((μ.prod μ).prod (μ.prod μ)) _)).trans
  apply (measureReal_biUnion_finset_le (shifts d) e).trans
  apply (sum_le_card_nsmul _ _ _ (fun z _ => X.shift_mass μ n z)).trans_eq
  rw [nsmul_eq_mul,shifts_card,Nat.cast_pow]
  norm_num

end Observation
end EntropySlopes
