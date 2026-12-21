import LocalPollard.PhaseFoldSup

/-! The exact minimum at prescribed input masses and prescribed target mean. -/

open MeasureTheory Set Topology
open Filter hiding join
noncomputable section
open TerminalDensity TerminalDensity.LocalAdd
namespace LocalPollard.PhaseFold

open Arc PeriodicScore

open ArcReal
variable {n : ℕ} {r θ p q a : ℝ}

theorem unique_length (hθ : θ ∈ Icc (0 : ℝ) 1) (hr : r ∈ Ioc (0 : ℝ) 1)
    (hn : 0 < (n : ℝ)) (he : (n+θ)*r = 1) (hp : p ∈ Icc (0 : ℝ) 1) :
    ∃! u, u ∈ Icc (0 : ℝ) 1 ∧ foldedMass θ r u = p := by
  have hw : 0 < 1-θ*r := by linarith only [he,mul_pos hn hr.1]
  have hm : StrictMono (foldedMass θ r) := by
    intro u v huv
    rw [foldedMass_eq,foldedMass_eq,splitMass,splitMass]
    exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left huv hw)
      (mul_le_mul_of_nonneg_left (min_le_min_right θ huv.le) hr.1.le)
  have hx : θ*p ∈ Icc 0 θ := ⟨mul_nonneg hθ.1 hp.1,mul_le_of_le_one_right hθ.1 hp.2⟩
  obtain ⟨u,hu,hc⟩ := center hθ ⟨hr.1.le,hr.2⟩ hp hx
  have hf : foldedMass θ r u = p := by rw [hc,splitMass]; ring
  exact ⟨u,⟨hu,hf⟩,fun v hv => hm.injective (hv.2.trans hf.symm)⟩

def costs (r p q a : ℝ) : Set ℝ :=
  {J | ∃ P Q T : ℝ → ℝ, Band P ∧ Band Q ∧ Profile T ∧ Function.Periodic T r ∧
     mass P = p ∧ mass Q = q ∧ block T 0 r = a*r ∧ triple P Q T = J}

theorem prescribed (hθ : θ ∈ Icc (0 : ℝ) 1) (hr : r ∈ Ioc (0 : ℝ) 1)
    (hn : 0 < (n : ℝ)) (he : (n+θ)*r = 1) (hp : p ∈ Icc (0 : ℝ) 1)
    (hq : q ∈ Icc (0 : ℝ) 1) (ha : a ∈ Icc (0 : ℝ) 1) :
    ∃ u ∈ Icc (0 : ℝ) 1, ∃ v ∈ Icc (0 : ℝ) 1,
      foldedMass θ r u = p ∧ foldedMass θ r v = q ∧
      IsLeast (costs r p q a) (layerCost θ r u v a) := by
  obtain ⟨u,⟨hu,hu'⟩,fu⟩ := unique_length hθ hr hn he hp
  obtain ⟨v,⟨hv,hv'⟩,fv⟩ := unique_length hθ hr hn he hq
  refine ⟨u,hu,v,hv,hu',hv',?_,?_⟩
  · exact ⟨pulses θ u (n+θ),pulses θ v (n+θ),target θ a (n+θ),
      pulses_band _ _ _,pulses_band _ _ _,target_profile _ _ _,target_periodic _ _ he,
      (pulses_mass hθ hu (n := n) rfl he).trans hu',
      (pulses_mass hθ hv (n := n) rfl he).trans hv',target_block θ ha he 0,
      pulses_triple hθ hu hv ha (n := n) rfl he⟩
  · rintro J ⟨P,Q,T,hP,hQ,hT,fT,mp,mq,mt,rfl⟩
    obtain ⟨x,hx,y,hy,mx,my,hl⟩ := reduce hP hQ hT fT hn hθ ⟨hr.1.le,hr.2⟩ he
    rw [block_eq,mul_comm a] at mt
    rwa [fu x ⟨hx,mx.trans mp⟩,fv y ⟨hy,my.trans mq⟩,mul_left_cancel₀ hr.1.ne' mt] at hl

end LocalPollard.PhaseFold
