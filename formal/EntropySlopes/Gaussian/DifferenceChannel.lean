import EntropySlopes.Gaussian.Label
import EntropySlopes.Gaussian.BitCurve

/-!
# The two singleton blocks of a lattice difference

The full signal is the scaled difference of two independent uniform
points. Its entropy is bounded above by the log of the difference count.
Each singleton signal is injective on the original lattice.
-/

open Real Finset Filter EntropyIncrements
open scoped Topology
noncomputable section

namespace EntropySlopes.Gaussian

open EntropyIncrements.Gauss Lattice Uniform

namespace Line

abbrev Points := Fin 1 → ℤ

theorem zeroth_injective : Function.Injective (fun z : Points => z 0) := by
  intro x y h
  funext i
  rw [Subsingleton.elim i 0]
  exact h

def coord (n : ℕ) (z : Points) := signal n z 0

def signed (n : ℕ) (j : Bool) (z : Points) :=
  if j then coord n z else -coord n z

theorem coord_injective (n : ℕ) : Function.Injective (coord n) := by
  intro z y h
  apply zeroth_injective
  unfold coord signal at h
  dsimp only
  exact_mod_cast (div_left_inj' (show (2:ℝ)^n ≠ 0 by positivity)).mp h

theorem signed_injective (n : ℕ) (j : Bool) : Function.Injective (signed n j) := by
  intro z y h
  apply coord_injective n
  cases j <;> simpa [signed] using h

variable (n : ℕ) (D : Finset Points)

def value (j : Bool) (z : ↥D) := signed n j z.val

def slot (j : Bool) : Finset Bool := {j}

theorem slots_pack (i : Bool) :
    (∑ j, if i ∈ slot j then (1:ℝ) else 0) ≤ 1 := by
  cases i <;> simp [slot]

abbrev whole := blockSum (Ω := fun _ => ↥D) (value n D) univ
abbrev oneSlot (j : Bool) := blockSum (Ω := fun _ => ↥D) (value n D) (slot j)

theorem oneSlot_eq (j : Bool) : oneSlot n D j = observe D j (signed n j) := by
  funext a
  simp [oneSlot,blockSum,slot,observe,value]

theorem whole_eq (a : Bool → ↥D) :
    whole n D a = coord n ((a true).val - (a false).val) := by
  simp only [whole,blockSum,Fintype.sum_bool,value,signed,if_true,Bool.false_eq_true,
    if_false,coord,signal,Pi.sub_apply,Int.cast_sub]
  ring

variable {D} (hD : D.Nonempty)

def data (hD : D.Nonempty) :
    RealData (fun _ : Bool => 1) (entropy (law D) (whole n D))
      (fun j => entropy (law D) (oneSlot n D j)) :=
  productData (Ω := fun _ => ↥D) (flat_pos hD) (flat_sum hD)
    (value n D) slot (fun _ => 1) (fun _ => zero_le_one) slots_pack

include hD

theorem oneSlot_entropy (j : Bool) :
    entropy (law D) (oneSlot n D j) = log D.card := by
  rw [oneSlot_eq,marginal_injective hD _ _ (signed_injective n j)]

theorem whole_entropy : entropy (law D) (whole n D) ≤ log (differences D).card := by
  have he : univ.image (whole n D) ⊆ (differences D).image (coord n) := by
    intro y hy
    obtain ⟨a,_,rfl⟩ := mem_image.mp hy
    rw [whole_eq]
    exact mem_image_of_mem _ (mem_differences.mpr
      ⟨_,(a true).property,_,(a false).property,rfl⟩)
  have hc := (card_le_card he).trans card_image_le
  obtain ⟨z,hz⟩ := hD
  have hp : (univ.image (whole n D)).Nonempty :=
    ⟨_,mem_image_of_mem _ (mem_univ (fun _ => (⟨z,hz⟩ : ↥D)))⟩
  exact (entropy_card (whole n D) (law_pos ⟨z,hz⟩) (law_sum ⟨z,hz⟩)).trans
    (log_le_log (card_pos_real hp) (Nat.cast_le.mpr hc))

theorem deficit (t : ℝ) :
    (Pair.curve (data n hD)).deficit t - (Pair.curve (data n hD)).deficit 0 ≤
      logb 2 (differences D).card - logb 2 D.card := by
  refine (Pair.deficit_bound (data n hD) t).trans ?_
  rw [oneSlot_entropy n hD,oneSlot_entropy n hD,Real.logb,Real.logb]
  have h := div_le_div_of_nonneg_right (whole_entropy n hD) Pair.log2_pos.le
  rw [show (log D.card+log D.card)/2 = log D.card by ring]
  exact sub_le_sub h le_rfl

end Line
end EntropySlopes.Gaussian
