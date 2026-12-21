import BooleanLayers.Power
import BooleanLayers.Constant

/-! The finite-event proposition, with the improved rounding constant. -/

noncomputable section
namespace BooleanLayers.Source

open Finset

variable {ι : Type*} [Fintype ι] [LinearOrder ι]
variable (s : Source ι) {q P : ℝ} {a : ι}

theorem priced_atom (hq : 1 < q) (hmax : ∀ i, s.p i ≤ s.p a) (i : ι) :
    let T := s.escort hq
    T.p i * T.w i * (1-T.w i/T.w a) ≤ s.p a ^ q / s.Z q * coefficient q := by
  let T := s.escort hq
  have h₀ := div_pos (T.positive i) (T.positive a)
  have h₁ := (div_le_one (T.positive a)).mpr ((T.rank i a).mpr (hmax i))
  have hw := div_pos (Real.rpow_pos_of_pos (s.pos a) q) (s.Z_pos q)
  dsimp only
  rw [s.tilted_mass hq,s.atom_ratio hq i a,mul_assoc]
  exact mul_le_mul_of_nonneg_left (coefficient_bound hq h₀ h₁) hw.le

theorem prefix_bound (hq : 1 < q) (hmax : ∀ i, s.p i ≤ s.p a) (hp : (s.escort hq).IsBest P) :
    let T := s.escort hq
    ∃ j, T.delta (Table.initial j) ≤ T.risk P + s.p a ^ q / s.Z q * coefficient q := by
  obtain ⟨i,j,hj⟩ := (s.escort hq).best_round hp (a := a) hmax
  exact ⟨j,hj.trans (add_le_add le_rfl (s.priced_atom hq hmax i))⟩

theorem finite_events (hq : 1 < q) :
    let T := s.escort hq
    ∃ (a : ι) (P : ℝ) (A : Finset ι),
      (∀ i, s.p i ≤ s.p a) ∧
      T.IsBest P ∧ T.EventBest A ∧
      T.Feasible P (T.fill P) ∧ T.risk P = T.splitTV P (T.fill P) ∧
      (∀ (V : ℝ) (x : ι → ℝ), 0 < V → T.Feasible V x → T.risk P ≤ T.splitTV V x) ∧
      (∀ V, T.IsBest V ↔ V ∈ T.candidates ∧ ∀ U ∈ T.candidates, T.risk V ≤ T.risk U) ∧
      (T.delta A = T.risk P ↔ ∃ i, T.IsBest (T.ending i)) ∧
      (∀ i, T.IsBest (T.ending i) → T.EventBest (Table.initial i)) ∧
      T.risk P ≤ T.delta A ∧
      T.delta A ≤ T.risk P + s.p a ^ q / s.Z q * coefficient q ∧
      T.risk P + s.p a ^ q / s.Z q * coefficient q < T.risk P + s.p a ^ q / s.Z q / 4 := by
  let T := s.escort hq
  obtain ⟨a,hmax⟩ := T.heaviest
  obtain ⟨P,hp⟩ := T.best_exists
  obtain ⟨A,ha⟩ := T.event_exists
  refine ⟨a,P,A,hmax,hp,ha,T.feasible_fill hp.1 hp.2.1,T.risk_split hp.1 hp.2.1,?_,
    fun _ => T.best_iff,T.attained_iff hp ha,fun _ => T.best_initial,T.best_lower hp ha.1,?_,?_⟩
  · intro V x hv hx
    rw [T.risk_split hp.1 hp.2.1]
    exact T.best_split hp hv hx
  · obtain ⟨j,hj⟩ := s.prefix_bound hq (a := a) hmax hp
    exact (ha.2 _ (Table.initial_nonempty j)).trans hj
  · apply add_lt_add_right
    rw [show s.p a ^ q / s.Z q / 4 = s.p a ^ q / s.Z q * (1/4) by ring]
    exact mul_lt_mul_of_pos_left (coefficient_lt hq)
      (div_pos (Real.rpow_pos_of_pos (s.pos a) q) (s.Z_pos q))

end BooleanLayers.Source
