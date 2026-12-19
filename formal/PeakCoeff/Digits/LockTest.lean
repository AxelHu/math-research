import PeakCoeff.Digits.LockConstants

/-! Explicit phase tests. Each sign of the phase shift must pass;
all inequalities are strict at zero. -/

noncomputable section
namespace PeakDigits
open Real Set Filter Topology

def rising (s : ℕ) (η : ℝ) := slope s*cos η + tilt s*sin η
def potential (s : ℕ) (η u : ℝ) := slope s*cos η*u + (jump s-tilt s*u)*sin η

structure Test (s : ℕ) (η : ℝ) : Prop where
  small : |η|<contact s/2
  positive : 0<rising s η
  start : -(2*(jump s-π*tilt s)*sin η) < gap (contact s) η 0
  middle : -(2*jump s*sin η) < gap (contact s) η (edge s)
  finish : -(2*jump s*sin η) < gap (contact s) η π
  support : 0 < gap (contact s) η π

def Certified (s : ℕ) (δ : ℝ) : Prop := Test s δ ∧ Test s (-δ)

theorem test_near {s : ℕ} (hs : 3≤s) :
    ∀ᶠ η : ℝ in 𝓝 0, Test s η := by
  obtain ⟨h0,h1,h2⟩ := gap_tests hs
  have he : ∀ᶠ η : ℝ in 𝓝 0, |η|<contact s/2 :=
    continuous_abs.continuousAt.eventually_lt continuousAt_const
      (by simpa only [abs_zero] using half_pos (contact_pos s))
  have hr : ∀ᶠ η : ℝ in 𝓝 0, 0<rising s η :=
    continuousAt_const.eventually_lt (show ContinuousAt (rising s) 0 by unfold rising; fun_prop)
      (by simpa [rising] using slope_pos hs)
  have hgap (u : ℝ) : ContinuousAt (fun η => gap (contact s) η u) 0 := by
    unfold gap
    fun_prop
  have hnear (u c : ℝ) (hu : 0<gap (contact s) 0 u) :
      ∀ᶠ η : ℝ in 𝓝 0, -(c*sin η)<gap (contact s) η u :=
    (show ContinuousAt (fun η => -(c*sin η)) 0 by fun_prop).eventually_lt (hgap u)
      (by simpa using hu)
  have hp : ∀ᶠ η : ℝ in 𝓝 0, 0<gap (contact s) η π :=
    continuousAt_const.eventually_lt (hgap π) h2
  filter_upwards [he,hr,hnear 0 (2*(jump s-π*tilt s)) h0,hnear (edge s) (2*jump s) h1,
    hnear π (2*jump s) h2,hp] with η hη hη' ha hb hc hd
  exact ⟨hη,hη',ha,hb,hc,hd⟩

theorem certified_near {s : ℕ} (hs : 3≤s) :
    ∃ ε>0,∀ δ : ℝ, |δ|<ε → Certified s δ := by
  obtain ⟨ε,hε,h⟩ := Metric.eventually_nhds_iff.mp (test_near hs)
  simp only [Real.dist_eq,sub_zero] at h
  exact ⟨ε,hε,fun δ hδ => ⟨h hδ,h (by rw [abs_neg]; exact hδ)⟩⟩

theorem certified_zero {s : ℕ} (hs : 3≤s) : Certified s 0 := by
  obtain ⟨ε,hε,h⟩ := certified_near hs
  exact h 0 (by rwa [abs_zero])

namespace Test
variable {s : ℕ} {η t : ℝ} (h : Test s η) (hs : 3≤s)
include h hs

theorem cos_pos : 0<cos η := by
  have hu := (abs_lt.mp h.small)
  exact cos_pos_of_mem_Ioo (by constructor <;> linarith [contact_le hs,pi_pos])

theorem gap_nonneg (ht : t∈Icc 0 π) : 0≤gap (contact s) η t :=
  gap_support (contact_pos s) (contact_le hs) h.small.le h.support.le ht

theorem gap_eq (ht : t∈Icc 0 π) (he : gap (contact s) η t=0) : t=contact s := by
  have ha := contact_pos s
  have hb := contact_le hs
  rcases lt_trichotomy t (contact s) with hl|hl|hl
  · have hh := gap_left hb h.small.le ⟨ht.1,hl.le⟩ ⟨ha.le,le_rfl⟩ hl
    rw [gap_zero,he] at hh
    exact (lt_irrefl _ hh).elim
  · exact hl
  rcases le_total t (turn (contact s) η) with hu|hu
  · have hh := gap_middle ha hb h.small.le ⟨le_rfl,hl.le.trans hu⟩ ⟨hl.le,hu⟩ hl
    rw [gap_zero,he] at hh
    exact (lt_irrefl _ hh).elim
  have hh := (gap_right ha hb h.small.le).antitoneOn ⟨hu,ht.2⟩ ⟨hu.trans ht.2,le_rfl⟩ ht.2
  exact ((h.support.trans_le hh).ne he.symm).elim

theorem gap_after (ht : t∈Icc (edge s) π) : -(2*jump s*sin η)<gap (contact s) η t := by
  exact (lt_min h.middle h.finish).trans_le
    (gap_far (contact_pos s) (contact_le hs) h.small.le (contact_lt_edge hs).le
      (edge_le hs) (min_le_left _ _) (min_le_right _ _) ht)

end Test
end PeakDigits
