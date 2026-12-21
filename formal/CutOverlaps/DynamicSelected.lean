import CutOverlaps.DynamicFloor

/-! Conditioning after the prefix chooses the direction. Only the
finitely many choices attached to this block are needed, even for
an uncountable family of possible directions. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter
open scoped Classical Function
namespace CutOverlaps.Dictionary.Past.Dynamic
open Finset
variable {A ι : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    (p : Process A) {a j : ℕ}

variable (W : ι → Word A a → Prop) (u : Word A j → ι) {ρ : ℝ}
    {B : Set (Path A)} (mB : MeasurableSet[history A 0] B)
    (lo : ∀ v, ∀ᵐ x ∂p.law, x ∉ B →
          8*ρ ≤ posterior (history A 0) p.law (prefixEvent (W v)) x)

include lo in
theorem block_floor {S : Set (Path A)} (m : MeasurableSet[history A j] S)
    (clear : ∀ x ∈ S, shift j x ∉ B)
    (w : Word A j) (fixed : ∀ x ∈ S, block 0 j x = w) :
    8*ρ * p.law.real S ≤ p.law.real (S ∩ hit W u) := by
  let U := shift (-(j:ℤ)) ⁻¹' S
  have low : ∀ᵐ x ∂p.law, x ∈ U →
      8*ρ ≤ posterior (history A 0) p.law (prefixEvent (W (u w))) x := by
    filter_upwards [lo (u w)] with x hx
    intro h
    apply hx
    have e : shift j (shift (-(j:ℤ)) x) = x := by
      funext i
      simp [shift]
    exact e ▸ clear _ h
  have e : U ∩ prefixEvent (W (u w)) = shift (-(j:ℤ)) ⁻¹' (S ∩ hit W u) := by
    ext x
    change (_ ∧ _) ↔ shift (-(j:ℤ)) x ∈ S ∩ hit W u
    rw [Set.mem_inter_iff,hit_shift]
    exact and_congr_right fun h => by rw [fixed _ h]
  have z := post_lower p.law (sub A 0) (recent m) (prefix_measurable _) low
  rw [e,shift_mass p _ ((sub A j _ m).inter ((sub _ _ _ (measurable_hit W u)))),
    shift_mass p _ (sub A j _ m)] at z
  exact z

include lo mB in
theorem selected_floor (pos : 0 < ρ) :
    ∀ᵐ x ∂p.law, shift j x ∉ B →
      4*ρ ≤ posterior (history A j) p.law (hit W u) x := by
  let f := posterior (history A j) p.law (hit W u)
  let E := (shift j ⁻¹' B)ᶜ ∩ {x | f x < 4*ρ}
  have mE : MeasurableSet[history A j] E :=
    (earlier mB j).compl.inter (measurableSet_lt (posterior_known _ _ _) measurable_const)
  have each (w : Word A j) :
      ∀ᵐ x ∂p.law, x ∉ E ∩ MobiusOverlaps.Cuts.cylinder 0 w := by
    let S := E ∩ MobiusOverlaps.Cuts.cylinder 0 w
    have mS : MeasurableSet[history A j] S := mE.inter (read w)
    have h := block_floor p W u lo mS (fun _ h => h.1.1) w (fun _ h => h.2)
    have k := post_upper p.law (sub A j) mS (sub _ _ _ (measurable_hit W u))
      (d := 4*ρ) (fun _ h => le_of_lt h.1.2)
    have z : p.law.real S = 0 := by
      by_contra ne
      exact (not_lt.mpr (h.trans k)) (mul_lt_mul_of_pos_right (by linarith only [pos])
        (lt_of_le_of_ne measureReal_nonneg (Ne.symm ne)))
    exact ae_iff.mpr (by simpa [S] using ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp z))
  filter_upwards [ae_all_iff.mpr each] with x hx
  intro h
  exact not_lt.mp (fun lt => hx (block 0 j x) ⟨⟨h,lt⟩,rfl⟩)

end CutOverlaps.Dictionary.Past.Dynamic
