import ReflectedPins.SupportPrice

/-! Optimized rounded charging on every point of the support, including q = p. -/

noncomputable section
open Finset Real
open scoped Classical

namespace ReflectedPins


variable {p : ℕ} {q s t u : ℝ} {X B M : ℝ → ℝ}

theorem Trace.rounded (H : Trace p q X M) (hM : Counter M)
    (hX : ContinuousOn X clock) (hq : q ≤ p) (hp : 0 < rate p q)
    (hu : u ∈ active M) : roundedGamma p q*M u ≤ Z p X u := by
  have hq' : 0 < q := by unfold rate at hp;linarith only [hq,hp]
  have hw : (⌈q⌉₊:ℝ)-1 < q := by linarith only [Nat.ceil_lt_add_one hq'.le]
  obtain ⟨r,hr,hc,hg,hs⟩ := rounded_candidate hq hp
  have hh : 0 < (p:ℝ)-r+1 := by linarith only [hr]
  have hs' : Set.Ico (bonus q) (roundedGamma p q) ⊆ {z : ℝ | z*M u ≤ Z p X u} := by
    intro z hz
    have hgap : (p-q)*(z-bonus q) < rate p q*(p-r+1) := by
      rcases hq.eq_or_lt with hv|hv
      · have ht := mul_pos hp hh
        rw [hv,sub_self,zero_mul]
        rw [hv] at ht
        exact ht
      · exact (mul_lt_mul_of_pos_left (show z-bonus q < roundedGamma p q-bonus q by
          linarith only [hz.2]) (sub_pos.mpr hv)).trans_le hs
    have g : Gain p q (z-bonus q) r := ⟨hp,sub_nonneg.mpr hz.1,sub_pos.mpr hgap,hh.le⟩
    exact (H.charged hw (sub_nonneg.mpr (Nat.le_ceil q)) le_rfl
      (by linarith only [hw]) (hz.2.le.trans hc) g).charge hM hX
        ((bonus_pos q).trans hz.1) hu
  have hh' : IsClosed {z : ℝ | z*M u ≤ Z p X u} :=
    isClosed_le (continuous_id.mul continuous_const) continuous_const
  have hl := closure_minimal hs' hh'
  rw [closure_Ico hg.ne] at hl
  exact hl ⟨hg.le,le_rfl⟩

theorem Trace.integer_charge (H : Trace p q X M) (hM : Counter M)
    (hX : ContinuousOn X clock) (hq : q ≤ p) (hp : 0 < rate p q)
    (hu : u ∈ active M) : gamma0 p q*M u ≤ Z p X u := by
  have hn := hM.mono (show (0:ℝ) ∈ clock from ⟨le_rfl,zero_le_one⟩) hu.1 hu.1.1
  rw [hM.zero] at hn
  exact (mul_le_mul_of_nonneg_right (integer_floor hq hp) hn).trans
    (H.rounded hM hX hq hp hu)

theorem SampleTrace.rounded_bound (H : SampleTrace p q s t X M)
    (hM : Counter M) (hX : ContinuousOn X clock) (T : Endpoint p q s t X B M)
    (hq : q ≤ p) (hp : 0 < rate p q) (ht : (p:ℝ)/2 ≤ t) :
    critical (p+1) s t (roundedGamma p q) ≤ 0 := by
  obtain ⟨r,_,_,hg,_⟩ := rounded_candidate hq hp
  exact T.bound hM ht hp.le ((bonus_pos _).trans hg.le)
    (fun _ hu => H.trace.rounded hM hX hq hp hu)

end ReflectedPins
