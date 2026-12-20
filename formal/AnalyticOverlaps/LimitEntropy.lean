import AnalyticOverlaps.SlotLetters
import Mathlib.Analysis.SpecificLimits.Basic

/-! Entropy increases along nested reports. The limit at fixed n is a
finite stopping statement. Its stopping level need not be uniform in n. -/

noncomputable section
namespace AnalyticOverlaps.Limit
open AnalyticOverlaps.Slot Finset Real Filter
open scoped Classical Topology

variable {X A Y C : Type*}

/-- Every fibre of a is contained in a fibre of c. -/
def Refines (a : X → A) (c : X → C) : Prop :=
  ∀ x y, a y = a x → c y = c x

lemma Refines.comp {a : X → A} {c : X → C} {b : C → Y}
    (h : Refines a c) : Refines a (b ∘ c) :=
  fun x y he => congrArg b (h x y he)

variable [Fintype X] {w : X → ℝ} {a : X → A} {c : X → C}

/-- Unconditional entropy of a finite random variable in bits, with
preimages of a common value combined before taking logarithms. -/
def info (w : X → ℝ) (a : X → A) := entropy w a (fun _ => ())

lemma info_nonneg (hw : ∀ x, 0 < w x) (a : X → A) : 0 ≤ info w a :=
  entropy_nonneg hw a _

lemma surprise_blank (w : X → ℝ) (a : X → A) (x : X) :
    surprise w a (fun _ => ()) x = log (∑ y, w y) - log (mass w a x) := by
  have hu : mass w (fun _ => ()) x = ∑ y, w y := by simp [mass, cell]
  have hd : mass w (fun y => ((), a y)) x = mass w a x :=
    mass_congr (fun _ => by simp)
  simp only [surprise, hu, hd]

lemma info_diff (h : Refines a c) (w : X → ℝ) :
    info w a - info w c = entropy w a c := by
  have hm (x : X) : mass w (fun y => (c y, a y)) x = mass w a x := by
    apply mass_congr
    intro y
    exact ⟨fun he => congrArg Prod.snd he, fun he => Prod.ext (h x y he) he⟩
  have hstep (x : X) : surprise w a (fun _ => ()) x -
      surprise w c (fun _ => ()) x = surprise w a c x := by
    rw [surprise_blank, surprise_blank, surprise, hm]
    ring
  simp only [info, entropy, ← sub_div, ← sum_sub_distrib, ← mul_sub, hstep]

lemma info_mono (hw : ∀ x, 0 < w x) (h : Refines a c) :
    info w c ≤ info w a :=
  sub_nonneg.mp ((info_diff h w).symm ▸ entropy_nonneg hw a c)

lemma info_congr (hw : ∀ x, 0 < w x) (h : Refines a c) (h' : Refines c a) :
    info w a = info w c := le_antisymm (info_mono hw h') (info_mono hw h)

def gain (w : X → ℝ) (Q : ℕ → X → Y) (r : ℕ) :=
  entropy w (Q (r+1)) (Q r)

variable {Q : ℕ → X → Y}

lemma sum_gain (h : ∀ r, Refines (Q (r+1)) (Q r)) (w : X → ℝ) (m : ℕ) :
    ∑ r ∈ range m, gain w Q r = info w (Q m) - info w (Q 0) := by
  simp only [gain, ← info_diff (h _)]
  exact sum_range_sub (fun r => info w (Q r)) m

/-- The first limit, in the refinement level. All scales are summed
before n changes. The product label a need not distinguish spellings. -/
theorem hasSum_gain (hw : ∀ x, 0 < w x)
    (h : ∀ r, Refines (Q (r+1)) (Q r))
    (hcoarse : ∀ r, Refines a (Q r))
    (hexact : ∀ᶠ r in atTop, Refines (Q r) a) :
    HasSum (gain w Q) (info w a - info w (Q 0)) := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun r => entropy_nonneg hw (Q (r+1)) (Q r)) _).mpr
  apply tendsto_nhds_of_eventually_eq
  filter_upwards [hexact] with r hr
  exact (sum_gain h w r).trans (congrArg (fun x => x - info w (Q 0))
    (info_congr hw hr (hcoarse r)))

end AnalyticOverlaps.Limit
