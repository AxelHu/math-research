import CutOverlaps.DynamicSelected

/-! Small marginal tests stay rare after any predictable
selection. For this side of the estimate only the reverse cut
is needed. We pay for one selected event, not for the number
of directions. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter
open scoped Classical Function
namespace CutOverlaps.Dictionary.Past.Dynamic
open Finset
variable {A ι : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    (p : Process A) {a j : ℕ}


theorem selected_small {b : ℝ} (hb : 0 < b) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (a : ℕ) (W : ι → Word A a → Prop),
      (∀ v, p.law.real (prefixEvent (W v)) ≤ ε) →
        ∀ (j : ℕ) (u : Word A j → ι), p.law.real (hit W u) ≤ b := by
  have ac : Uniformly (fun _ : Unit => joint p.law 0) (fun _ => p.law) := by
    intro ε h
    obtain ⟨D,d,g⟩ := truncate p.reverse_cut h
    exact ⟨D,d,fun _ => g⟩
  obtain ⟨t,ht,cut⟩ := ac.small hb
  refine ⟨t,ht,?_⟩
  intro n W hi k u
  have m := sub _ _ _ (measurable_hit W u)
  rw [←shift_mass p (-(k:ℤ)) m]
  have h := m.preimage (measurable_shift (-(k:ℤ)))
  refine le_of_lt (cut () _ h (splice_bound p h ?_))
  intro x
  refine (measureReal_mono ?_).trans (hi (u (block 0 k (shift (-(k:ℤ)) x))))
  intro y hy
  have eq : block 0 k (shift (-(k:ℤ)) (splice 0 (x,y))) =
      block 0 k (shift (-(k:ℤ)) x) := by
    funext i
    simp [block,shift,splice,show (i.val:ℤ) + -(k:ℤ) < 0 by omega]
  have hh := (hit_shift W u (splice 0 (x,y))).mp hy
  have next : block 0 n (splice 0 (x,y)) = block 0 n y := by
    simpa only [Nat.cast_zero] using after_splice 0 n x y
  simpa only [prefixEvent,Set.mem_setOf_eq,eq,next] using hh

abbrev Policy (A ι : Type*) (a : ℕ) := ∀ i : ℕ, Word A (i*a) → ι

def visits {Ω : Type*} (E : ℕ → Set Ω) (m : ℕ) (x : Ω) : ℝ :=
  ∑ i ∈ range m, (E i).indicator (fun _ => (1:ℝ)) x

def events (W : ι → Word A a → Prop) (u : Policy A ι a) (i : ℕ) := hit W (u i)

theorem few_visits {τ b : ℝ} (pos : 0 < τ) (hb : 0 < b) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (a : ℕ) (W : ι → Word A a → Prop),
      (∀ v, p.law.real (prefixEvent (W v)) ≤ ε) →
        ∀ (u : Policy A ι a) (m : ℕ), 0 < m →
          p.law.real {x | τ * m < visits (events W u) m x} ≤ b := by
  obtain ⟨ε,hε,h⟩ := selected_small (ι := ι) p (mul_pos pos hb)
  refine ⟨ε,hε,?_⟩
  intro n W lo u m live
  let E := events W u
  have me (i) : MeasurableSet (E i) := sub _ _ _ (measurable_hit W (u i))
  let f (i) := (E i).indicator (fun _ => (1:ℝ))
  have it (i) : Integrable (f i) p.law := (integrable_const _).indicator (me i)
  have nn : 0 ≤ᵐ[p.law] visits E m := by
    refine ae_of_all _ fun x => sum_nonneg fun i _ => ?_
    simp only [Set.indicator]
    split <;> norm_num
  have v := mul_meas_ge_le_integral_of_nonneg nn
    (integrable_finset_sum (range m) (fun i _ => it i)) (τ*m)
  have p0 := mul_pos pos (Nat.cast_pos (α := ℝ) |>.mpr live)
  apply le_of_mul_le_mul_left _ p0
  refine (mul_le_mul_of_nonneg_left
    (measureReal_mono (show {x | τ * m < visits E m x} ⊆ {x | τ*m ≤ visits E m x} from
      fun x hx => (show τ*m < visits E m x from hx).le)) p0.le).trans (v.trans ?_)
  unfold visits
  rw [integral_finset_sum (range m) (fun i _ => it i)]
  have each (i) : (∫ x, f i x ∂p.law) ≤ τ*b := by
    change (∫ x, (E i).indicator (1:Path A → ℝ) x ∂p.law) ≤ _
    rw [integral_indicator_one (me i)]
    exact h _ W lo _ (u i)
  refine (sum_le_sum fun i _ => each i).trans_eq ?_
  rw [sum_const,card_range,nsmul_eq_mul]
  ring

end CutOverlaps.Dictionary.Past.Dynamic
