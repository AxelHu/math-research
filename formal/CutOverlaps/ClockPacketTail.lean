import CutOverlaps.Products

/-! The entire suffix strictly after the position being tested. -/

open MobiusOverlaps.Cuts
namespace DistinctPressure.PacketGain.Clock

def tail {A : Type*} {l : ℕ} (i : Fin l) (w : Word A l) :=
  fun j : {j : Fin l // i < j} => w j.val

end DistinctPressure.PacketGain.Clock
