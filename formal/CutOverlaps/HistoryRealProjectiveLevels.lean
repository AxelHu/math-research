import CutOverlaps.HistoryRealProjectiveAction
import CutOverlaps.PacketGainFreshWord

/-! Real and complex distinct maps are in exact bijection, at all
word lengths. The matching relation mentions no spellings. -/
noncomputable section
open Set Filter Topology Metric RealMultipliers MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.Pressure DistinctPressure.Pressure.Interval
open scoped Classical Pointwise
namespace CutOverlaps.History.Sets.IntervalCase
variable {A : Type*} {G : Generators A} {f : A → ℂ → ℂ} {Ω : Set ℂ} {K : Set unitInterval}
    {x y : ℂ} {n : ℕ}

namespace Bridge
variable (b : Bridge G)

variable {a d : Function.End b.Ω} {g h : LipEnd unitInterval}

open PacketGain

def Match (a : Function.End b.Ω) (g : LipEnd unitInterval) :=
  ∀ x : unitInterval, act a (point x) = point (g • x)

theorem unit : b.Match 1 1 := fun x => act_one (b.sub (point_in x))

theorem append (same : b.Match a g) (i : A) :
    b.Match (a * domainLetter b.F i) (g * G.letter i) := by
  intro x
  rw [act_mul _ _ (b.sub (point_in x)),Function.comp_apply,
    at_point _ (b.sub (point_in x))]
  change act a (b.f i (point x)) = _
  rw [b.letter]
  exact same (G.restrict i x)

theorem unique_right (l : b.Match a g) (r : b.Match a h) : g = h := by
  apply LipEnd.extensional.mpr
  intro x
  exact Subtype.ext (Complex.ofReal_injective ((l x).symm.trans (r x)))

variable [Fintype A]

theorem unique_left (c : Core b.F (copy K))
    (ha : a ∈ level b.F n) (hd : d ∈ level b.F n)
    (l : b.Match a g) (r : b.Match d g) : a = d := by
  apply (c.detects ha hd).mp
  rintro _ ⟨x,_,rfl⟩
  exact (l x).trans (r x).symm

variable [Nonempty A]

theorem up (hg : g ∈ G.family.system.maps n) :
    ∃ a ∈ level b.F n, b.Match a g := by
  induction n generalizing g with
  | zero =>
    have e : g = 1 := Finset.mem_one.mp (by simpa only [Pressure.System.maps,pow_zero] using hg)
    exact ⟨_,one_mem b.F,e.symm ▸ b.unit⟩
  | succ n ih =>
    obtain ⟨h,hh,i,rfl⟩ := last_letter hg
    obtain ⟨a,ha,eq⟩ := ih hh
    rw [level_add]
    exact ⟨_,Finset.mul_mem_mul ha (letter_mem b.F i),b.append eq i⟩

private theorem zero_map {α : Type*} [Monoid α] (S : Pressure.System α) :
    1 ∈ S.maps 0 := by simp [Pressure.System.maps]

private theorem add_map {α : Type*} [Monoid α] (S : Pressure.System α)
    {a b : α} (ha : a ∈ S.maps n) (hb : b ∈ S.letters) : a*b ∈ S.maps (n+1) := by
  rw [Pressure.System.maps,pow_succ]
  exact Finset.mul_mem_mul ha hb

theorem down (ha : a ∈ level b.F n) :
    ∃ g ∈ G.family.system.maps n, b.Match a g := by
  induction n generalizing a with
  | zero =>
    have e : a = 1 := Finset.mem_one.mp (by simpa only [level,pow_zero] using ha)
    exact ⟨1,zero_map _,e.symm ▸ b.unit⟩
  | succ n ih =>
    rw [level,pow_succ] at ha
    obtain ⟨a,mem,y,hy,rfl⟩ := Finset.mem_mul.mp ha
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨g,hg,eq⟩ := ih mem
    exact ⟨_,add_map _ hg (G.mem_letters.mpr ⟨i,rfl⟩),b.append eq i⟩

end Bridge

end CutOverlaps.History.Sets.IntervalCase
