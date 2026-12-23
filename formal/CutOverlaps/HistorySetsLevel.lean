import CutOverlaps.HistorySourcePoint
import CutOverlaps.HistoryComplexStrict
import DistinctPressure.PressureRoot

/-! Holomorphic products with equality on the actual open domain.
No choice of a point or of a spelling enters the finite levels. -/

noncomputable section
open Set Filter Topology RealMultipliers MobiusOverlaps.Cuts
open scoped Classical Pointwise
namespace CutOverlaps.History.Sets
open Components TestGeometry
variable {A : Type*} {f : A → ℂ → ℂ} {Ω K : Set ℂ} {o x y : ℂ} {n m : ℕ}
    {a b : Function.End Ω}


def act (a : Function.End Ω) (z : ℂ) : ℂ :=
  if h : z ∈ Ω then (a ⟨z,h⟩ : ℂ) else 0

theorem at_point (a : Function.End Ω) {z : ℂ} (hz : z ∈ Ω) :
    act a z = (a ⟨z,hz⟩ : ℂ) := dif_pos hz

theorem into (a : Function.End Ω) : MapsTo (act a) Ω Ω := by
  intro z hz
  rw [at_point a hz]
  exact Subtype.property _

theorem act_mul (a b : Function.End Ω) : EqOn (act (a*b)) (act a ∘ act b) Ω := by
  intro z hz
  rw [Function.comp_apply,at_point _ hz,at_point b hz,at_point a (b ⟨z,hz⟩).property]
  rfl

theorem act_one : EqOn (act (1 : Function.End Ω)) id Ω :=
  fun _ hz => at_point _ hz

theorem act_ext : EqOn (act a) (act b) Ω ↔ a = b := by
  refine ⟨fun h => ?_,by rintro rfl; exact fun _ _ => rfl⟩
  funext z
  apply Subtype.ext
  exact (at_point a z.property).symm.trans ((h z.property).trans (at_point b z.property))

variable (F : OpenFamily Ω f)

def read (w : List A) : Function.End Ω := (w.map (domainLetter F)).prod

theorem read_word (w : List A) : EqOn (act (read F w)) (RealMultipliers.word f w) Ω := by
  induction w with
  | nil => exact act_one
  | cons i w ih =>
    intro z hz
    rw [show read F (i :: w) = domainLetter F i * read F w by simp [read],
      act_mul _ _ hz,Function.comp_apply,at_point _ (into _ hz)]
    exact congrArg (f i) (ih hz)

variable [Fintype A]

def letters := Finset.univ.image (domainLetter F)

def level (n : ℕ) := (letters F)^n

theorem mem_level : a ∈ level F n ↔ ∃ w : List A, w.length = n ∧ read F w = a := by
  induction n generalizing a with
  | zero =>
    rw [level,pow_zero,Finset.mem_one]
    constructor
    · rintro rfl
      exact ⟨[],rfl,rfl⟩
    rintro ⟨w,h,rfl⟩
    rw [List.length_eq_zero_iff.mp h]
    rfl
  | succ n ih =>
    rw [level,pow_succ',Finset.mem_mul]
    constructor
    · rintro ⟨b,hb,c,hc,rfl⟩
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨w,hw,rfl⟩ := ih.mp hc
      exact ⟨i::w,by simp [hw],by simp [read]⟩
    rintro ⟨(_|⟨i,w⟩),h,rfl⟩
    · simp at h
    exact ⟨domainLetter F i,Finset.mem_image_of_mem _ (Finset.mem_univ _),
      read F w,ih.mpr ⟨w,Nat.succ.inj h,rfl⟩,by simp [read]⟩

theorem level_nonempty [Nonempty A] (n : ℕ) : (level F n).Nonempty :=
  (Finset.univ_nonempty.image _).pow

theorem read_mem (w : List A) : read F w ∈ level F w.length :=
  (mem_level F).mpr ⟨w,rfl,rfl⟩

theorem hol (ha : a ∈ level F n) : AnalyticOnNhd ℂ (act a) Ω := by
  obtain ⟨w,_,rfl⟩ := (mem_level F).mp ha
  intro z hz
  exact (F.hol w z hz).congr (mem_of_superset (F.op.mem_nhds hz) fun _ h => (read_word F w h).symm)

theorem level_add (m n : ℕ) : level F (m+n) = level F m * level F n :=
  pow_add _ m n

end CutOverlaps.History.Sets
