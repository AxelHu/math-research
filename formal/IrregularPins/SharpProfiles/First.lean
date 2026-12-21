import IrregularPins.SharpProfiles.Definitions

/-! Closed window tests, the first time the right endpoint minimizes, and the last contact. -/

noncomputable section
open Set Filter
open scoped Classical

namespace SharpProfiles


def band := Icc (1/2:ℝ) 1
def window (x : ℝ) := Icc (2*x-1) x

def tests (A g : ℝ → ℝ) := {x | x ∈ band ∧ ∀ y ∈ window x, g x ≤ A y}
def First (A : ℝ → ℝ) (v : ℝ) := IsLeast (tests A A) v

variable {A g : ℝ → ℝ} {v x : ℝ}

theorem band_sub : band ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc (by norm_num) le_rfl

theorem window_sub (hx : x ∈ band) : window x ⊆ Icc (0:ℝ) 1 :=
  Icc_subset_Icc (by linarith [hx.1]) hx.2

def clipped (y x : ℝ) := min x (max (2*x-1) y)

theorem clipped_mem (hx : x ∈ band) (y : ℝ) : clipped y x ∈ window x :=
  ⟨le_min (by linarith [hx.2]) (le_max_left _ _),min_le_left _ _⟩

theorem tests_closed (ha : ContinuousOn A (Icc 0 1)) (hg : ContinuousOn g band) :
    IsClosed (tests A g) := by
  have ht : tests A g = ⋂ y : ℝ, {x | x ∈ band ∧ g x ≤ A (clipped y x)} := by
    ext x
    rw [mem_iInter]
    constructor
    · exact fun h y => ⟨h.1,h.2 _ (clipped_mem h.1 y)⟩
    · intro h
      refine ⟨(h 0).1,fun y hy => ?_⟩
      have he : clipped y x = y := by rw [clipped,max_eq_right hy.1,min_eq_right hy.2]
      exact he ▸ (h y).2
  rw [ht]
  apply isClosed_iInter
  intro y
  have hc : Continuous (clipped y) :=
    continuous_id.min (((continuous_id.const_mul 2).sub continuous_const).max continuous_const)
  exact isClosed_Icc.isClosed_le hg
    (ha.comp hc.continuousOn (fun _ hx => window_sub hx (clipped_mem hx y)))

theorem first_hit (ha : ContinuousOn A (Icc 0 1)) : ∃ v : ℝ, First A v := by
  have hc : IsCompact (tests A A) :=
    isCompact_Icc.of_isClosed_subset (tests_closed ha (ha.mono band_sub)) (fun _ hx => hx.1)
  apply hc.exists_isLeast
  refine ⟨1,⟨by norm_num,le_rfl⟩,?_⟩
  intro y hy
  have he : y = 1 := le_antisymm hy.2 (by linarith [hy.1])
  rw [he]

theorem First.band (H : First A v) : v ∈ band := H.1.1

theorem First.minimum (H : First A v) : ∀ y ∈ window v, A v ≤ A y := H.1.2

/-- The contact is taken before or at the left endpoint of the first window.
Only the one-sided lower bound on A between the two contacts will be used. -/
theorem last_contact (ha : ContinuousOn A (Icc 0 1)) (H : First A v) (h₀ : A 0 ≤ A v) :
    ∃ u ∈ Icc 0 (2*v-1), A u = A v ∧ ∀ y ∈ Icc u v, A u ≤ A y := by
  let w := 2*v-1
  have hw : 0 ≤ w := by unfold w; linarith [H.band.1]
  have hwv : w ≤ v := by unfold w; linarith [H.band.2]
  have hw₁ := hwv.trans H.band.2
  have hz : A v ≤ A w := H.minimum _ ⟨le_rfl,hwv⟩
  have hc := ha.mono (Icc_subset_Icc (le_refl (0:ℝ)) hw₁)
  let K := {x | x ∈ Icc 0 w ∧ A x = A v}
  have hK : IsCompact K :=
    isCompact_Icc.of_isClosed_subset (isClosed_Icc.isClosed_eq hc continuousOn_const)
      (fun _ hx => hx.1)
  obtain ⟨x,hx,hx'⟩ := intermediate_value_Icc hw hc (show A v ∈ Icc (A 0) (A w) from ⟨h₀,hz⟩)
  obtain ⟨u,hu,hmax⟩ := hK.exists_isGreatest ⟨x,hx,hx'⟩
  refine ⟨u,hu.1,hu.2,?_⟩
  intro y hy
  rw [hu.2]
  rcases le_total w y with h|h
  · exact H.minimum _ ⟨h,hy.2⟩
  by_contra! he
  obtain ⟨r,hr,hr'⟩ := intermediate_value_Icc h
    (ha.mono (Icc_subset_Icc (hu.1.1.trans hy.1) hw₁))
    (show A v ∈ Icc (A y) (A w) from ⟨he.le,hz⟩)
  have hr₁ : r ≤ u := hmax (show r ∈ K from ⟨⟨hu.1.1.trans (hy.1.trans hr.1),hr.2⟩,hr'⟩)
  exact he.ne ((congrArg A (le_antisymm (hr.1.trans hr₁) hy.1)).trans hu.2)

end SharpProfiles
