import CutOverlaps.VariableCells

noncomputable section

/-! The unconditioned natural-scale observation of
a stationary source word, with its integer duration.
No auxiliary marker table occurs in this definition. -/

open MobiusOverlaps.Cuts Set
namespace CutOverlaps.Dictionary.Natural
open Transfer

variable {A K : Type*} [Fintype K] (s : A → RatioMark K) (c : A → Space K)

def reading (n : ℕ) (x : Path A) :=
  localCell (multiply s n x) (Affine.point (RatioMark.linear s) c n x)

theorem depends (n : ℕ) : Depends n (reading s c n) := by
  intro x y e
  unfold reading Affine.point
  rw [multiply_depends s n e,
    multiply_depends (Affine.letter (RatioMark.linear s) c) n e]

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]

def word (n : ℕ) : Cells (Path A) :=
  let g := fun w : Word A n => reading s c n (extend w)
  Cells.byLabel (fun x => g (block 0 n x)) (fun z => prefix_measurable (fun w => g w = z))
    ((finite_range g).subset (by rintro _ ⟨x,rfl⟩; exact mem_range_self _))

theorem word_at (n : ℕ) (x y : Path A) :
    y ∈ (word s c n).atPoint x ↔ reading s c n y = reading s c n x := by
  have e (z : Path A) : reading s c n (extend (block 0 n z)) = reading s c n z :=
    depends _ _ n (read_extend (block 0 n z))
  change reading s c n (extend (block 0 n y)) = reading s c n (extend (block 0 n x)) ↔ _
  rw [e,e]

def charge (p : Process A) (n : ℕ) := entropyOf p (word s c n)

end CutOverlaps.Dictionary.Natural

/-! Apply the mesh estimate after fixing the ordered
multipliers. The particular grid is the unshifted one
from the terminal part of the posterior data. -/

open MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Dictionary.Layout
open Transfer Cells

variable {A K : Type*} [Fintype K] {N n m : ℕ} {S : Finset ℕ}
    (a : Layout N n m S) (s : A → RatioMark K) (c : A → Space K)
    (q : Fin m → Law (Path A)) (j : Fin m)

def natural (x : Samples q) :=
  Natural.reading s c (a.len j) (Rectangle.value q j x)

def endLevel (x : Samples q) :=
  (a.frames s c).start ((a.frames s c).marks q x) j

def location (x : Samples q) :=
  (a.frames s c).field q x j (Rectangle.value q j x)

theorem covered (x y : Samples q)
    (same : (a.frames s c).marks q y = (a.frames s c).marks q x)
    (near : a.natural s c q j y = a.natural s c q j x) :
    (2:ℝ)^a.endLevel s c q j x *
      dist (a.location s c q j x) (a.location s c q j y) ≤ Natural.width K := by
  let z := (a.frames s c).marks q x
  let u := before z j.val
  let r := z j
  let f := (a.view s c).value q j
  have eq : Natural.localCell r (f x) = Natural.localCell r (f y) := by
    have e := near.symm
    change Natural.localCell r (f x) =
      Natural.localCell ((a.frames s c).marks q y j) (f y) at e
    rwa [same] at e
  have ht : a.endLevel s c q j x = (u*r).level :=
    congrArg RatioMark.level (before_succ z j)
  have hy : a.location s c q j y = u.act (f y) := by
    change (before ((a.frames s c).marks q y) j.val).act (f y) = _
    rw [same]
  rw [ht,hy]
  exact Natural.close u r eq

theorem terminal_fee (P : Measure (Samples q)) [IsProbabilityMeasure P] :
    (a.frames s c).endCost q P j ≤
      Natural.fee K (Natural.width K) + price P (a.natural s c q j) := by
  let z := label ((a.frames s c).marks q)
  let cells := label (a.natural s c q j)
  refine (Shared.signal P (label ((a.frames s c).terminal q j)) z cells).trans
    (add_le_add ?_ ?_)
  · apply Natural.bound (a.endLevel s c q j) (a.location s c q j) P
    · exact fun _ _ h => congrArg (fun z => (a.frames s c).start z j) h.1
    exact fun x y h => a.covered s c q j x y h.1 h.2
  exact entropy_mono P MeasurableSet.univ cells
    (show z.refines (blank _) by intro x; rw [blank_at]; exact Set.subset_univ _)

end CutOverlaps.Dictionary.Layout

/-! Every absolute terminal bill is bounded by one
unconditioned word entropy plus a dimensional constant. -/

open MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Dictionary.Layout
open Transfer

variable {A K : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    [Nonempty A] [Fintype K] {p : Process A} (hp : p.Positive)
    {N n m : ℕ} {S : Finset ℕ} (a : Layout N n m S)
    (s : A → RatioMark K) (c : A → Space K) (j : Fin m)

theorem natural_price :
    price (a.joint hp) (a.natural s c (a.laws hp) j) = Natural.charge s c p (a.len j) := by
  unfold Natural.charge
  refine Eq.trans ?_ (entropy_shift p (Natural.word s c (a.len j)) (a.pos j.val))
  apply price_read (a.source hp)
  intro x y
  rw [natural,natural,a.value,a.value,Natural.depends s c _ (a.part_eq y j),
    Natural.depends s c _ (a.part_eq x j)]
  exact (Natural.word_at s c (a.len j) (shift (a.pos j.val) x) (shift (a.pos j.val) y)).symm

theorem single_end :
    (a.frames s c).endCost (a.laws hp) (a.joint hp) j ≤
      Natural.fee K (Natural.width K) + Natural.charge s c p (a.len j) :=
  (a.terminal_fee s c (a.laws hp) j (a.joint hp)).trans_eq
    (congrArg (_ + ·) (a.natural_price hp s c j))

end CutOverlaps.Dictionary.Layout
