import CutOverlaps.HistorySetsGap
import CutOverlaps.PairOpenTransfer

/-! A holomorphic coordinate change acts on the actual maps
at each fixed length, including exact coincidences. -/

noncomputable section
open Set Filter Topology RealMultipliers MobiusOverlaps.Cuts
open scoped Classical Pointwise
namespace CutOverlaps.History.Sets
open DistinctPressure.Pressure
variable {A : Type*} {f : A → ℂ → ℂ} {Ω K : Set ℂ} {o x y : ℂ} {n m : ℕ}
    {a b : Function.End Ω}



variable {U : Set ℂ} {g : A → ℂ → ℂ} {h k : ℂ → ℂ} {s D : ℝ}
    {F : OpenFamily Ω f} {G : OpenFamily U g}

structure Change (F : OpenFamily Ω f) (G : OpenFamily U g) (h k : ℂ → ℂ)
    : Prop extends Chart Ω U h k where
  letters : ∀ i, ∀ z ∈ Ω, g i (h z) = h (f i z)

namespace Change
variable (C : Change F G h k)

include C

theorem reverse : Change G F k h :=
  ⟨C.toChart.flip,fun _ _ hz => C.toChart.reverse_letters
    (fun i => (F.letter i).maps) C.letters hz⟩

theorem image (c : Core F K) : Core G (h '' K) where
  compact := c.compact.image_of_continuousOn (C.hol.continuousOn.mono c.sub)
  live := c.live.image _
  sub := image_subset_iff.mpr (C.forward.mono_left c.sub)
  forward := by
    rintro i _ ⟨x,hx,rfl⟩
    exact ⟨_,c.forward i hx,(C.letters i x (c.sub hx)).symm⟩
  back := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨i,y,hy,rfl⟩ := c.back x hx
    exact ⟨i,h y,mem_image_of_mem h hy,C.letters i _ (c.sub hy)⟩

theorem undo (c : Core F K) : k '' (h '' K) = K := by
  exact LeftInvOn.image_image (C.left.mono c.sub)

def move (a : Function.End Ω) : Function.End U :=
  fun y => ⟨h (act a (k y)),C.forward (into a (C.backward y.property))⟩

theorem action (a : Function.End Ω) (hx : x ∈ Ω) :
    act (C.move a) (h x) = h (act a x) := by
  rw [at_point _ (C.forward hx)]
  exact congrArg (fun z => h (act a z)) (C.left hx)

theorem injective : Function.Injective C.move := by
  intro a b eq
  apply act_ext.mp
  intro x hx
  apply C.left.injOn (into a hx) (into b hx)
  rw [←C.action a hx,←C.action b hx,eq]

theorem move_read (w : List A) : C.move (read F w) = read G w := by
  apply act_ext.mp
  intro y hy
  suffices aux : ∀ x ∈ Ω, act (C.move (read F w)) (h x) = act (read G w) (h x) by
    simpa only [C.right hy] using aux _ (C.backward hy)
  intro x hx
  rw [C.action _ hx,read_word F _ hx,read_word G _ (C.forward hx)]
  induction w with
  | nil => rfl
  | cons i w ih =>
    change h (f i (RealMultipliers.word f w x)) = g i (RealMultipliers.word g w (h x))
    rw [←ih,C.letters i _ (F.maps w hx)]

variable [Fintype A]

theorem in_level (ha : a ∈ level F n) : C.move a ∈ level G n := by
  obtain ⟨w,rfl,rfl⟩ := (mem_level F).mp ha
  rw [C.move_read]
  exact read_mem G w

theorem level_eq (n : ℕ) : level G n = (level F n).image C.move := by
  ext a
  constructor
  · intro ha
    obtain ⟨w,rfl,rfl⟩ := (mem_level G).mp ha
    exact Finset.mem_image.mpr ⟨_,read_mem F w,C.move_read w⟩
  intro ha
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
  exact C.in_level hb

end Change

end CutOverlaps.History.Sets
