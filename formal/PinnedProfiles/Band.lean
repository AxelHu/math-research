import PinnedProfiles.Witness
import PinnedProfiles.LocalProfile
import PinnedProfiles.Accuracy
import PinnedProfiles.Middle

/-! Combine rank-dependent microcovers, noise accuracy, heavy children and all reverse tests. -/

noncomputable section
open Finset SpreadProjections
open scoped Classical

namespace PinnedProfiles


def cutoff (d : ℝ) (b : ℕ) := 1 / (two (d*b) * two b)

theorem cutoff_pos (d : ℝ) (b : ℕ) : 0 < cutoff d b :=
  one_div_pos.mpr (mul_pos (two_pos _) (two_pos _))

def noiseCost (d W : ℝ) (b J : ℕ) := J * (W / (cutoff d b / 2))

def lightCost (ζ : ℝ) (b J : ℕ) := 2^J * (1 / two b) ^ (18*ζ/3*J)

def countCost (n c m J : ℕ) (d κ v e ζ M : ℝ) :=
  M * 2^J * two (logProduct n c m J d κ v e) * (two (d*width c m)) ^ (18*ζ * J)

variable {Ω I Γ H K : Type*} [Fintype Ω] [Fintype I] [Fintype Γ] [Fintype H] [Fintype K]
  {J n D₀ c m : ℕ} (T : Tilt Ω I J) (R : Γ → ReverseTree Ω H K J (width c m))

/-- The witness principle for an angular root. The rank and radial failures
are common to all parents with the same observation. The covers themselves
can depend on the parent and offset. -/
def Spatial (noise : Ω → Prop) (n D₀ : ℕ) (d κ v e ζ ε a u : ℝ) :=
  ∀ hd : 0 < T.delta, RootCovers T.cell
    (active T hd (accurate T.μ T.cell J (cutoff d (width c m)) noise))
    (eligible T R hd (fun j _ => middle n D₀ (width c m) ζ j)
      (cutoff d (width c m)) ε a u) n D₀ c m J d κ v e

theorem band_energy {B d κ v e ζ ε a u W M : ℝ} (noise : Ω → Prop)
    (hw : Window n D₀ c m J) (ht : (D₀:ℝ) + width c m ≤ n/3) (hj : 1 ≤ ζ*J)
    (hd : 0 ≤ d) (hk : 0 ≤ κ) (he : 0 ≤ e) (hv : v ≤ d-1)
    (hz : 0 < ζ) (hz' : 18*ζ ≤ 1) (hε : 0 < ε) (ha : 0 < a) (hu : 0 < u)
    (hB : 0 < B) (hb : ∀ x, T.A J x ≤ B)
    (hn : T.μ.mass noise ≤ W)
    (hf : Fanout T.cell J (two (d*width c m))) (hm : 0 ≤ M)
    (hl : Leaves T.μ T.cell T.E J M)
    (hs : Spatial T R noise n D₀ d κ v e ζ ε a u) :
    T.delta ≤ max
      (4*B*(noiseCost d W (width c m) J + lightCost ζ (width c m) J +
        countCost n c m J d κ v e ζ M)/(18*ζ/3))
      (B * Real.exp (-(loss Γ (width c m) ε a u (18*ζ)) * J)) := by
  by_cases hδ : 0 < T.delta
  · let p := cutoff d (width c m)
    let A := accurate T.μ T.cell J p noise
    have hp := cutoff_pos d (width c m)
    have hJ : 0 < J := by
      by_contra! hh
      have he : (J:ℝ) = 0 := by exact_mod_cast Nat.eq_zero_of_le_zero hh
      norm_num [he] at hj
    have htime := hw.long_enough hz (hw.enough_time ht) hj
    have hbad : T.μ.mass (discarded T.E A) ≤ noiseCost d W (width c m) J := by
      apply (T.μ.mass_mono (B := fun x => ¬ A x) (fun _ hx => hx.2)).trans
      exact (inaccurate_mass T.μ T.cell J hp noise).trans
        (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hn (by positivity)) (Nat.cast_nonneg _))
    obtain ⟨P,hp'⟩ := profiles T.μ hw hd hk he hv (hs hδ)
    have hleaf : Leaves T.μ T.cell (active T hδ A) J M := fun x hx => hl x hx.1
    have hfew := compress_profile hp' hf (two_one (by positivity)) hleaf hm (18*ζ*J)
    exact witness_energy T R hδ (p:=p) (mid:=fun j _ => middle n D₀ (width c m) ζ j)
      hJ hB hb hε ha hu (by positivity : 0 < 18*ζ) hz' (fun _ _ _ => htime)
      hbad (light_tail T.μ T.cell T.nested hf (two_pos _) (two_one (Nat.cast_nonneg (width c m))) _)
      hfew
  · exact (le_of_not_gt hδ).trans (le_max_of_le_right (by positivity))

end PinnedProfiles
