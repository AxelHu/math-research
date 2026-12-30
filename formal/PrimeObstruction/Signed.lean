import PrimeObstruction.FieldSum
import CayleyGame.Words

/-! # Signed letters and alternating lists -/

namespace PrimeObstruction

variable {ι : Type*}

abbrev Letter (ι : Type*) := ι × Bool
abbrev Signed (ι : Type*) := List (Letter ι)

/-- Assign alternating signs to an ordinary word, starting with b. -/
def signed (b : Bool) : List ι → Signed ι
  | [] => []
  | i::l => (i,b)::signed (!b) l

lemma signed_append (b : Bool) (l : List ι) :
    ∃ c, ∀ r, signed b (l++r) = signed b l ++ signed c r := by
  induction l generalizing b with
  | nil => exact ⟨b, fun _ => rfl⟩
  | cons i l ih =>
    obtain ⟨c, hc⟩ := ih (!b)
    exact ⟨c, fun r => by rw [List.cons_append, signed, hc, signed, List.cons_append]⟩

end PrimeObstruction
