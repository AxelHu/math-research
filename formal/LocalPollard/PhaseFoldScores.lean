import LocalPollard.PhaseFoldReduce
import LocalPollard.ArcRealScores

/-! The physical score sets lie between the centered model and its monotone closure. -/

open MeasureTheory Set Topology
open Filter hiding join
noncomputable section
open TerminalDensity TerminalDensity.LocalAdd
namespace LocalPollard.PhaseFold

open Arc PeriodicScore

open ArcReal

variable {P Q T : ℝ → ℝ} {n : ℕ} {h r θ b : ℝ}

/-- All trials with an exact test-periodic target. Both input profiles are arbitrary. -/
def exactScores (h : ℝ) : Set ℝ :=
  {s | ∃ (P Q T : ℝ → ℝ) (b : ℝ), Band P ∧ Band Q ∧ Profile T ∧
     Function.Periodic T h ∧ 0 ≤ b ∧ Tested T h b ∧ ratio P Q T h b = s}

/-- A shorter-period single arc may have any phase or length. -/
def shortScores (n : ℕ) (θ h : ℝ) : Set ℝ :=
  {s | ∃ (P Q : ℝ → ℝ) (φ a b : ℝ), Band P ∧ Band Q ∧ a ∈ Icc (0 : ℝ) 1 ∧
     0 ≤ b ∧ Tested (target φ a (n+θ)) h b ∧ ratio P Q (target φ a (n+θ)) h b = s}

theorem score_mem (hp : Band P) (hq : Band Q) (ht : Profile T)
    (ft : Function.Periodic T r) (hn : 0 < (n : ℝ))
    (hθ : θ ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc (0 : ℝ) 1) (he : (n+θ)*r = 1)
    {test : ℝ → ℝ} (hb : b ∈ Icc (0 : ℝ) (test (mean (phase T r)))) :
    ratio P Q T h b ∈ envelope θ r h test := by
  obtain ⟨p,hp',q,hq',hm,hn',hl⟩ := reduce hp hq ht ft hn hθ hr he
  refine ⟨p,min p θ,q,min q θ,mean (phase T r),b,triple P Q T,split_center hθ.1 hp',
    split_center hθ.1 hq',mean_mem (phase_profile ht),hb,?_,?_⟩
  · rwa [← layerCost_eq]
  · rw [← foldedMass_eq, ← foldedMass_eq, hm, hn']
    rfl

theorem exact_sandwich (hθ : θ ∈ Icc (0 : ℝ) 1) (hh : h ∈ Ioc (0 : ℝ) 1)
    (hn : 0 < (n : ℝ)) (he : (n+θ)*h = 1) :
    cubeScores (exactRatio θ h) ⊆ exactScores h ∧ exactScores h ⊆ envelope θ h h id := by
  constructor
  · rintro s ⟨p,hp,q,hq,a,ha,rfl⟩
    obtain ⟨P,Q,T,hP,hQ,hT,fT,hb,_,_,_,hr⟩ := exact_realize hθ hh he hp hq ha
    exact ⟨P,Q,T,a,hP,hQ,hT,fT,ha.1,hb,hr⟩
  · rintro s ⟨P,Q,T,b,hP,hQ,hT,fT,b₀,hb,rfl⟩
    refine score_mem hP hQ hT fT hn hθ ⟨hh.1.le,hh.2⟩ he ⟨b₀,?_⟩
    have hx := hb 0 le_rfl (by linarith only [hh.2])
    rw [block_eq, mul_comm h] at hx
    exact le_of_mul_le_mul_right hx hh.1

theorem short_sandwich (hθ : θ ∈ Icc (0 : ℝ) 1) (hh : h ∈ Ioc (0 : ℝ) 1)
    (he : (n : ℝ)*h = 1) :
    cubeScores (shortRatio θ h) ⊆ shortScores n θ h ∧
      shortScores n θ h ⊆ envelope θ (shortPeriod θ h) h (PeriodicScore.window θ h) := by
  have hn : 0 < (n : ℝ) := lt_of_mul_lt_mul_right (by rw [zero_mul,he]; exact zero_lt_one) hh.1.le
  have hw : h ∈ Icc (0 : ℝ) 1 := ⟨hh.1.le,hh.2⟩
  have hr := short_scale hθ hh.1 he
  constructor
  · rintro s ⟨p,hp,q,hq,a,ha,rfl⟩
    exact ⟨pulses θ p (n+θ),pulses θ q (n+θ),θ,a,PeriodicScore.window θ h a,
      pulses_band _ _ _,pulses_band _ _ _,ha,(window_le hθ hw ha).1,
      (short_tested hθ ha hh he _).mpr le_rfl,ratio_eq hθ hp hq ha (n := n) rfl hr h _⟩
  · rintro s ⟨P,Q,φ,a,b,hP,hQ,ha,b₀,hb,rfl⟩
    refine score_mem hP hQ (target_profile _ _ _) (target_periodic _ _ hr) hn hθ
      (shortPeriod_bounds hθ hw).1 hr ⟨b₀,?_⟩
    have hphase := target_block φ ha hr 0
    rw [block_eq, mul_comm a] at hphase
    rw [mul_left_cancel₀ (right_ne_zero_of_mul_eq_one hr) hphase]
    have hd : θ*h ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg hθ.1 hh.1.le,(mul_le_of_le_one_left hh.1.le hθ.2).trans hh.2⟩
    exact (tested_iff ha hd hh (by rw [add_mul,he] : ((n : ℝ)+θ)*h = 1+θ*h) φ b).mp hb

end LocalPollard.PhaseFold
