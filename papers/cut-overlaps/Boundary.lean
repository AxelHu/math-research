import CutOverlaps

/-!
# Equality at the common-state bound

Theorems and examples of §§2.15–2.16 of *Exact overlaps and dimension
for stationary measures and conformal attractors*. Let d be the ambient
dimension, m the number of active states, B the minimum with a single
kernel and D the dimension of the stationary measure. The cut in these
results has the actual law absolutely continuous with respect to the
product of its two halves.

* If B = d, m ≥ 2 and d ≥ 2, a bounded density forces D > ⌈d/m⌉.
  In particular, if d = mk + 1 the value k + 1 is impossible.
* In the same dimensions mk + 1, every prescribed finite Young cost is
  compatible with equality. One example handles all finite power moments,
  with rowwise bounds. The collection of futures is chosen after the
  conull set. The simultaneous minorant can depend on the collection.
* For that very example every finite mean intersection is positive,
  while every limiting mean intersection is zero. The rigidity criteria
  below explain why the limit matters.

Here the rowwise past law at a future y has density D(x,y) with respect
to the original past marginal. SectionBounds supplies both the density
identity and normalization. The right side of each rigidity equivalence
ranges over words of arbitrary lengths.
-/

open Set Filter Topology MeasureTheory
open scoped ENNReal
open CutOverlaps.History.Junction
open CutOverlaps.History.Junction.Cost.Sharp

namespace BoundaryCheck

variable {A E : Type*} [MeasurableSpace A] [Fintype A] [Nonempty A]
    [MeasurableSingletonClass A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {g : SimInput A E} {p : Law A}

/-- Strict inequality at the lower integer bound. -/
theorem strict (h : Cost.Full p) (a : Cost.Spans g)
    (live : MemLp (Touch.h p) ∞ (MobiusOverlaps.Cuts.joint p.μ 0))
    (top : Cost.B p g.system = Module.finrank ℝ E)
    (hd : 2 ≤ Module.finrank ℝ E) (hm : 2 ≤ p.active.ncard) :
    (⌈(Module.finrank ℝ E:ℝ) / p.active.ncard⌉₊ : ℝ) < Cost.actual p g.system :=
  strict_ceiling h a live top hd hm

#check square
#print Border.FiniteYoung
#print Border.SectionBounds
#check Border.attain_vanishing
#check CutOverlaps.History.Tail.Record.build

#print blind
#print dMinus
#print dPlus
#check of_widths
#check of_all_orders

#print Intersection.w
#check Intersection.limit
#check Intersection.rigid
#check Intersection.rigid_all
#check Intersection.boundary

#check Touch.uncentered_floor
#check Touch.centered_floor
#check Touch.weak_floor

end BoundaryCheck

#print axioms BoundaryCheck.strict
#print axioms Border.attain_vanishing
#print axioms of_widths
#print axioms of_all_orders
#print axioms Intersection.rigid
#print axioms Touch.centered_floor
