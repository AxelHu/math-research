module
public import CommutingLifts.WittTrace
public import CommutingLifts.Ratio

/-!
# Comparison with sections in the actual Witt ring
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace WittCoordinates

open Matrix Multiplier Tensor

variable {K μ I : Type*} [Field K] [CharP K 2] [CommGroup μ] [Fintype I] [LinearOrder I]
variable {T Y : Matrix I I (WTwo 2 K)} {G H J : (Matrix I I (WTwo 2 K))ˣ}

lemma central (h : Commute T H.val) :
    Central (first T) (snd T) (reduce H) (snd H.val) := by
  constructor
  · exact h.map first
  · change prod₂ (first H.val) (snd H.val) (first T) (snd T) =
      prod₂ (first T) (snd T) (first H.val) (snd H.val)
    rw [← snd_mul,← snd_mul,h.eq]

lemma section_first (hs : G.val * H.val = J.val * deep Y) :
    reduce J = reduce G * reduce H := by
  apply Units.ext
  change first J.val = first G.val * first H.val
  rw [← map_mul,hs,map_mul,kernel_first,mul_one]

lemma section_second (hs : G.val * H.val = J.val * deep Y) :
    prod₂ (reduce G) (snd G.val) (reduce H) (snd H.val) =
      prod₂ (reduce G * reduce H) (snd J.val) 1 (sqEntries (first Y)) := by
  rw [← section_first hs]
  change prod₂ (first G.val) (snd G.val) (first H.val) (snd H.val) =
    prod₂ (first J.val) (snd J.val) 1 (sqEntries (first Y))
  rw [← snd_mul,hs,snd_mul,kernel_first,kernel_val]
  rfl

def value (χ : TraceData K μ) (T : Matrix I I (WTwo 2 K)) (X : Matrix I I K)
    (G : (Matrix I I (WTwo 2 K))ˣ) (D : Matrix I I K) :=
  cochain χ (first T) (snd T) X (reduce G) (snd G.val) D

/-- Insert any three genuine Witt lifts with their section defect.
Neither an abstract coordinate multiplication nor a lift of an
intertwining witness is assumed here. -/
theorem compare (χ : TraceData K μ) {X D E F : Matrix I I K}
    (ht : IsNilpotent (first T)) (hT : Chosen (first T) (snd T))
    (h : Commute T H.val) (hs : G.val * H.val = J.val * deep Y)
    (ha : Commute (first T) (first Y))
    (hd : bracket (first T) D = move (reduce G) X)
    (he : bracket (first T) E = move (reduce H) X)
    (hf : bracket (first T) F = move (reduce J) X) :
    let P := act (reduce H) D
    let L := P + E + F
    χ.psi (exponentTerm (first T) P E L F) * value χ T X J F =
      χ.psi (exponentTerm (replaceT (first T)) P E L F) *
        χ.psi (trace (first Y * X)) * value χ T X G D * value χ T X H E := by
  unfold value
  rw [section_first hs] at hf ⊢
  exact compare_factors χ ht hT (central h) hd he hf ha (section_second hs)

end WittCoordinates

end
end CommutingLifts
