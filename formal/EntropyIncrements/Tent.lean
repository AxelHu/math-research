import EntropyIncrements.Odds

/-!
# The two sides of the interval of resolutions

The maximizing shift is chosen independently for each channel.
Only the profile is used to build the envelope.
-/

open Finset Filter Real
open scoped Topology
noncomputable section

namespace EntropyIncrements

def tent (h : ℝ) (f : ℝ → ℝ) (t u : ℝ) :=
  exp (2*min u (h-u)) * odds (f (t+u))

structure Envelope (h : ℝ) (f : ℝ → ℝ) where
  g : C(ℝ,ℝ)
  unit : ∀ t, g t ∈ Set.Ico (0:ℝ) 1
  attain : ∀ t, ∃ u ∈ Set.Icc 0 h, odds (g t) = tent h f t u
  bound : ∀ t u, u ∈ Set.Icc 0 h → tent h f t u ≤ odds (g t)

namespace Profile

variable {H h : ℝ} (A : Profile H)

theorem enveloped (hh : 0 ≤ h) : Nonempty (Envelope h A.f) := by
  have hc : Continuous (fun p : ℝ × ℝ => tent h A.f p.1 p.2) := by
    have hc := A.cont.comp (continuous_fst.add continuous_snd :
      Continuous (fun p : ℝ × ℝ => p.1 + p.2))
    exact (continuous_const.mul
      (continuous_snd.min (continuous_const.sub continuous_snd))).rexp.mul
        (hc.div (continuous_const.sub hc)
          (fun p => sub_ne_zero.mpr (A.lt_one (p.1+p.2)).ne'))
  obtain ⟨M,hm⟩ := compact_maximum hh hc
  have n (t : ℝ) : 0 ≤ M t :=
    (mul_nonneg (exp_pos _).le
      (odds_nonneg (y := A.f (t+0)) ⟨A.nonneg _, A.lt_one _⟩)).trans
        ((hm t).2 0 ⟨le_rfl,hh⟩)
  let G : C(ℝ,ℝ) :=
    ⟨fun t => M t / (1+M t),M.continuous.div (continuous_const.add M.continuous)
      (fun t => ne_of_gt (by have := n t; positivity))⟩
  refine ⟨⟨G,fun t => (odds_inverse (n t)).1,?_,?_⟩⟩
  · intro t
    obtain ⟨u,hu,he⟩ := (hm t).1
    exact ⟨u,hu,(odds_inverse (n t)).2.trans he⟩
  · intro t u hu
    exact ((hm t).2 u hu).trans_eq (odds_inverse (n t)).2.symm

def envelope (hh : 0 ≤ h) := Classical.choice (A.enveloped hh)

end Profile

/-- Center the interval around the location of the input. -/
def Covers (h : ℝ) (f g : ℝ → ℝ) :=
  ∀ t d : ℝ, |d| ≤ h/2 → exp (h-2*|d|) * odds (f t) ≤ odds (g (t+d))

theorem Covers.reflect {h : ℝ} {f g : ℝ → ℝ} (c : Covers h f g) :
    Covers h (fun t => f (-t)) (fun t => g (-t)) := by
  intro t d hd
  simpa only [abs_neg,neg_add] using c (-t) (-d) (by rwa [abs_neg])

namespace Envelope

variable {h : ℝ} {f : ℝ → ℝ} (E : Envelope h f)

theorem center : Covers h f (fun t => E.g (t-h/2)) := by
  intro t d hd
  have hw : h/2-d ∈ Set.Icc 0 h := by
    obtain ⟨hl,hr⟩ := abs_le.mp hd
    constructor <;> linarith only [hl,hr]
  have he := E.bound (t+d-h/2) (h/2-d) hw
  have ha : 2 * min (h/2-d) (h-(h/2-d)) = h-2*|d| := by
    rcases le_total 0 d with hn|hn
    · rw [abs_of_nonneg hn,min_eq_left (by linarith only [hn])]
      ring
    · rw [abs_of_nonpos hn,min_eq_right (by linarith only [hn])]
      ring
  rw [tent,ha,show t+d-h/2+(h/2-d)=t by ring] at he
  exact he

end Envelope
end EntropyIncrements
