module
public import CommutingLifts.Tile

/-!
# The two vanishing sums
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

open Matrix
variable {K I : Type*} [Field K] [Fintype I] [LinearOrder I]

open Shape Sign Edge Tile

/-- Require the base relation and its derivative for the first pair. -/
def First (M : Labeling I K) : Prop :=
  M a * M b + M b * M a = 0 ∧
  M a * M y + M y * M a + M x * M b + M b * M x = 0

def Compatible (M : Labeling I K) : Prop :=
  First M ∧ First (turn M) ∧ First (turn (turn M))

structure Rule where
  tangent : Bool
  k : Edge
  l : Edge
  m : Edge
  n : Edge
  kind : Shape
  s : Sign
  u : Sign
  deriving Repr

namespace Rule

def trio (r : Rule) (i j : Edge) : List Tile :=
  [⟨r.kind,i,j,r.k,r.l,r.m,r.n,r.s,lt,r.u⟩,
   ⟨r.kind,i,j,r.k,r.l,r.m,r.n,r.s,eq,r.u⟩,
   ⟨r.kind,i,j,r.k,r.l,r.m,r.n,r.s,gt,r.u⟩]

def expand (r : Rule) : List Tile :=
  if r.tangent then
    r.trio a y ++ r.trio y a ++ r.trio x b ++ r.trio b x
  else
    r.trio a b ++ r.trio b a

lemma trio_value (r : Rule) (i j : Edge) (M : Labeling I K) :
    ((r.trio i j).map (value M)).sum =
    close r.kind (M r.k) (M r.l) (M r.m) (M r.n) r.s r.u (M i * M j) := by
  simp only [trio,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
    ← add_assoc,value]
  exact walk_sum ..

lemma expand_value (r : Rule) (M : Labeling I K) (h : First M) :
    (r.expand.map (value M)).sum = 0 := by
  unfold expand
  split
  · simp only [List.map_append,List.sum_append,trio_value,← close_add,h.2,close_zero]
  · simp only [List.map_append,List.sum_append,trio_value,← close_add,h.1,close_zero]

lemma expand_orbit (r : Rule) (M : Labeling I K) (h : Compatible M) :
    (r.expand.map (orbit M)).sum = 0 := by
  unfold orbit
  simp only [List.sum_map_add,expand_value _ _ h.1,expand_value _ _ h.2.1,
    expand_value _ _ h.2.2,add_zero]

lemma total_zero (rs : List Rule) (M : Labeling I K) (h : Compatible M) :
    ((rs.flatMap expand).map (orbit M)).sum = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,expand_orbit _ _ h,ih,zero_add]

end Rule

end
end CommutingLifts
