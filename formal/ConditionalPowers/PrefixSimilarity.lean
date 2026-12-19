import ConditionalPowers.BernoulliPrepend
import Mathlib.Tactic
noncomputable section
namespace ConditionalPowers.PrefixSimilarity
open BernoulliPrepend TransferStops
variable {A X : Type*}

/-- The actual IFS composition, ordered from the outermost letter to the
innermost; no separation or uniqueness of a coding address is used. -/
def iterate (S : A→X→X) : ℕ→(ℕ→A)→X→X
  | 0,_ => id
  | n+1,z => S (z 0) ∘ iterate S n (fun j=>z (j+1))

def catWord (n : ℕ) (z x : ℕ→A) (j:ℕ) := if j<n then z j else x (j-n)

theorem code_prefix (S : A→X→X) (code : (ℕ→A)→X)
    (rec : ∀ x, code x=S (x 0) (code (fun j=>x (j+1)))) (n : ℕ) (z x : ℕ→A) :
    code (catWord n z x) = iterate S n z (code x) := by
  induction n generalizing z with
  | zero =>
    change code (catWord 0 z x) = code x
    exact congrArg code (funext fun j=>by simp [catWord])
  | succ n ih =>
    have he : (fun j=>catWord (n+1) z x (j+1))=catWord n (fun j=>z (j+1)) x := by
      funext j
      simp [catWord]
    rw [rec (catWord (n+1) z x),he,ih]
    simp [catWord,iterate]

theorem tuple {I : Type*} {A T : I→Type*} (S : ∀ i,A i→T i→T i)
    (code : ∀ i,(ℕ→A i)→T i) (rec : ∀ i x, code i x=S i (x 0) (code i (fun j=>x (j+1))))
    (n : I→ℕ) (z x : Addr A) :
    (fun i => code i (prepend n z x i)) = fun i=>iterate (S i) (n i) (z i) (code i (x i)) :=
  funext fun i=>code_prefix (S i) (code i) (rec i) (n i) (z i) (x i)

#print axioms tuple
end ConditionalPowers.PrefixSimilarity
