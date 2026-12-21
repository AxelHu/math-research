import ReflectedPins.ContinuousGain

/-! The optimized coefficient on the entire limiting support and at the final spatial scale. -/

noncomputable section
open Finset Real
open scoped Classical

namespace ReflectedPins


variable {p : ℕ} {q s t : ℝ} {X B M : ℝ → ℝ}

theorem gamma_candidate (hq : q ≤ p) (hp : 0 < rate p q) :
    ∃ r : ℕ, (r:ℝ) ≤ p ∧ gamma p q ≤ r ∧ 0 < gamma p q ∧
      (p-q)*gamma p q ≤ rate p q*(p-r+1) := by
  obtain ⟨r,hr,he⟩ := attained p q
  have hr' : (r:ℝ) ≤ p := Nat.cast_le.mpr hr
  have h₀ : 0 < (p:ℝ) := by unfold rate at hp;linarith only [hp,hq]
  have h₁ : 0 < q := by unfold rate at hp;linarith only [hp,hq]
  have hh := mul_pos hp (by linarith only [hr'] : 0 < (p:ℝ)-r+1)
  have hg := (div_pos (mul_pos h₀ hp) h₁).trans_le (gamma_bound hq hp)
  refine ⟨r,hr',?_,hg,?_⟩
  · rw [he,reward]
    split
    · exact le_rfl
    · exact min_le_left _ _
  · rcases hq.eq_or_lt with hw|hw
    · rw [hw,sub_self,zero_mul]
      rw [hw] at hh
      exact hh.le
    rw [he,reward,if_neg hw.ne',mul_comm]
    exact (le_div_iff₀ (sub_pos.mpr hw)).mp (min_le_right _ _)

theorem Trace.optimized (H : Trace p q X M) (hM : Counter M)
    (hX : ContinuousOn X clock) (hq : q ≤ p) (hp : 0 < rate p q)
    {u : ℝ} (hu : u ∈ active M) :
    gamma p q*M u ≤ Z p X u := by
  obtain ⟨r,hr,hc,hg,hs⟩ := gamma_candidate hq hp
  have hh : 0 < (p:ℝ)-r+1 := by linarith only [hr]
  have hs' : Set.Ico 0 (gamma p q) ⊆ {z : ℝ | z*M u ≤ Z p X u} := by
    intro z hz
    apply H.charge hM hX (r:=r) _ (hz.2.le.trans hc) hu
    refine ⟨hp,hz.1,?_,hh.le⟩
    unfold slack
    apply sub_pos.mpr
    rcases hq.eq_or_lt with hw|hw
    · have hv := mul_pos hp hh
      rw [hw,sub_self,zero_mul]
      rw [hw] at hv
      exact hv
    · exact (mul_lt_mul_of_pos_left hz.2 (sub_pos.mpr hw)).trans_le hs
  have hh' : IsClosed {z : ℝ | z*M u ≤ Z p X u} :=
    isClosed_le (continuous_id.mul continuous_const) continuous_const
  have hl := closure_minimal hs' hh'
  rw [closure_Ico hg.ne] at hl
  exact hl ⟨hg.le,le_rfl⟩

theorem SampleTrace.bound (H : SampleTrace p q s t X M)
    (hM : Counter M) (hX : ContinuousOn X clock) (T : Endpoint p q s t X B M)
    (hq : q ≤ p) (hp : 0 < rate p q) (ht : (p:ℝ)/2 ≤ t) :
    critical (p+1) s t (gamma p q) ≤ 0 := by
  obtain ⟨r,_,_,hg,_⟩ := gamma_candidate hq hp
  exact T.bound hM ht hp.le hg.le (fun _ hu => H.trace.optimized hM hX hq hp hu)

end ReflectedPins
