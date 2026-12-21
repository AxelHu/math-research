import ConicDetection.Layouts

/-!
# A finite classification of balanced subsets of S₄

Normalize one column to the identity. The two permutations with a
given value at zero form one of 15 pairs. There are five choices
in the first fibre. A base-16 sum of incidence weights lets the
kernel check just 5 × 15³ small sums before testing the motions.
The weights provide only a necessary condition. Each motion is
verified on the original four symbols.
-/

namespace ConicDetection.Four.Orbit

abbrev Symbol := Fin 4
abbrev Row := Symbol → Symbol

/-- Six permutations in each of the four fibres at zero. -/
def entry : Symbol → Fin 6 → Row
  | 0 => ![![0,1,2,3], ![0,1,3,2], ![0,2,1,3], ![0,2,3,1], ![0,3,1,2], ![0,3,2,1]]
  | 1 => ![![1,0,2,3], ![1,0,3,2], ![1,2,0,3], ![1,2,3,0], ![1,3,0,2], ![1,3,2,0]]
  | 2 => ![![2,0,1,3], ![2,0,3,1], ![2,1,0,3], ![2,1,3,0], ![2,3,0,1], ![2,3,1,0]]
  | 3 => ![![3,0,1,2], ![3,0,2,1], ![3,1,0,2], ![3,1,2,0], ![3,2,0,1], ![3,2,1,0]]

/-- Ordered representatives of the unordered pairs in a fibre. -/
def duo : Fin 15 → Fin 6 × Fin 6 :=
  ![(0,1), (0,2), (0,3),
    (0,4), (0,5), (1,2),
    (1,3), (1,4), (1,5),
    (2,3), (2,4), (2,5),
    (3,4), (3,5), (4,5)]

def weight (f : Row) : ℕ :=
  16 ^ (f 1).val + 16 ^ (4 + (f 2).val) + 16 ^ (8 + (f 3).val)

def costs (j : Symbol) (k : Fin 15) : ℕ :=
  weight (entry j (duo k).1) + weight (entry j (duo k).2)

/-- Each nonzero argument has two occurrences of each symbol. -/
def target : ℕ := 0x222222222222

def select (j : Symbol) (k : Fin 15) (r : Bool) : Row :=
  entry j (if r then (duo k).2 else (duo k).1)

def rows (a b c d : Fin 15) : Fin 8 → Row :=
  ![select 0 a false, select 0 a true, select 1 b false, select 1 b true,
    select 2 c false, select 2 c true, select 3 d false, select 3 d true]

structure Motion where
  layout : Layout
  reverse : Bool
  u : Symbol × Fin 6
  v : Symbol × Fin 6

def Motion.left (m : Motion) := entry m.u.1 m.u.2

def Motion.right (m : Motion) := entry m.v.1 m.v.2

/-- Motions indexed by the four unordered pairs. For each motion, the
two codes refer to the permutations from 'entry'. They rename the rows
of the two tables independently. The catch-all is immaterial, since
'all_cases' checks the proposed motion on every surviving input. -/
def move : Fin 15 → Fin 15 → Fin 15 → Fin 15 → Motion
  | 0, 0, 14, 14 => ⟨.H, false, (0,0), (0,0)⟩
  | 0, 2, 14, 3 => ⟨.N, false, (0,0), (0,0)⟩
  | 0, 3, 8, 14 => ⟨.N, false, (0,1), (0,1)⟩
  | 0, 5, 14, 8 => ⟨.N, false, (0,1), (0,0)⟩
  | 0, 8, 3, 14 => ⟨.N, false, (0,0), (0,1)⟩
  | 0, 9, 14, 0 => ⟨.I, true, (0,0), (0,0)⟩
  | 0, 10, 8, 8 => ⟨.I, false, (0,1), (0,0)⟩
  | 0, 11, 7, 4 => ⟨.J, false, (1,0), (1,0)⟩
  | 0, 11, 8, 3 => ⟨.J, false, (0,0), (0,1)⟩
  | 0, 12, 3, 8 => ⟨.J, false, (0,0), (0,0)⟩
  | 0, 12, 4, 7 => ⟨.J, false, (1,0), (1,1)⟩
  | 0, 13, 3, 3 => ⟨.I, false, (0,0), (0,0)⟩
  | 0, 14, 0, 14 => ⟨.I, true, (0,1), (0,0)⟩
  | 1, 6, 14, 5 => ⟨.J, false, (1,0), (3,4)⟩
  | 1, 7, 7, 13 => ⟨.H, false, (0,4), (0,4)⟩
  | 1, 7, 8, 12 => ⟨.N, false, (0,4), (0,4)⟩
  | 1, 7, 12, 8 => ⟨.N, false, (0,5), (0,4)⟩
  | 1, 7, 13, 7 => ⟨.I, true, (0,2), (3,0)⟩
  | 1, 8, 7, 11 => ⟨.N, false, (0,4), (0,5)⟩
  | 1, 8, 8, 10 => ⟨.I, false, (0,2), (3,0)⟩
  | 1, 8, 12, 3 => ⟨.J, false, (0,4), (0,4)⟩
  | 1, 12, 7, 2 => ⟨.N, false, (0,5), (0,5)⟩
  | 1, 12, 8, 5 => ⟨.J, false, (0,4), (0,5)⟩
  | 1, 12, 12, 0 => ⟨.I, false, (0,0), (3,0)⟩
  | 1, 13, 7, 1 => ⟨.I, true, (0,0), (3,0)⟩
  | 1, 14, 6, 3 => ⟨.J, false, (1,0), (3,2)⟩
  | 2, 0, 14, 11 => ⟨.N, false, (0,0), (1,0)⟩
  | 2, 2, 14, 1 => ⟨.I, false, (0,0), (2,4)⟩
  | 2, 3, 8, 11 => ⟨.I, true, (0,1), (3,4)⟩
  | 2, 3, 12, 4 => ⟨.J, false, (0,2), (3,3)⟩
  | 2, 3, 13, 3 => ⟨.J, false, (0,4), (2,1)⟩
  | 2, 5, 14, 2 => ⟨.J, false, (0,0), (2,4)⟩
  | 2, 7, 3, 13 => ⟨.N, false, (0,4), (1,3)⟩
  | 2, 7, 4, 12 => ⟨.I, false, (0,2), (2,2)⟩
  | 2, 7, 11, 8 => ⟨.J, false, (0,4), (1,2)⟩
  | 2, 8, 3, 11 => ⟨.K, false, (0,0), (0,3)⟩
  | 2, 8, 4, 10 => ⟨.N, false, (0,2), (2,3)⟩
  | 2, 8, 10, 4 => ⟨.N, false, (0,3), (2,1)⟩
  | 2, 8, 11, 3 => ⟨.I, true, (0,2), (1,4)⟩
  | 2, 10, 8, 2 => ⟨.J, false, (0,2), (1,1)⟩
  | 2, 10, 13, 0 => ⟨.J, false, (1,0), (0,5)⟩
  | 2, 11, 8, 1 => ⟨.J, false, (0,4), (3,5)⟩
  | 2, 12, 3, 2 => ⟨.I, true, (0,0), (1,2)⟩
  | 2, 12, 4, 5 => ⟨.J, false, (0,2), (2,2)⟩
  | 2, 12, 11, 0 => ⟨.J, false, (0,0), (3,0)⟩
  | 2, 13, 3, 1 => ⟨.N, false, (0,5), (1,1)⟩
  | 2, 14, 0, 11 => ⟨.N, false, (0,1), (1,5)⟩
  | 2, 14, 2, 3 => ⟨.J, false, (0,0), (1,5)⟩
  | 2, 14, 5, 4 => ⟨.I, false, (0,1), (1,4)⟩
  | 3, 0, 12, 14 => ⟨.N, false, (0,1), (1,1)⟩
  | 3, 2, 7, 11 => ⟨.J, false, (0,4), (2,3)⟩
  | 3, 2, 8, 10 => ⟨.J, false, (0,2), (3,1)⟩
  | 3, 2, 12, 3 => ⟨.I, true, (0,0), (2,4)⟩
  | 3, 3, 6, 14 => ⟨.I, false, (0,1), (3,4)⟩
  | 3, 5, 7, 13 => ⟨.N, false, (0,5), (2,3)⟩
  | 3, 5, 8, 12 => ⟨.I, true, (0,2), (2,2)⟩
  | 3, 5, 12, 8 => ⟨.K, false, (0,0), (0,0)⟩
  | 3, 5, 13, 7 => ⟨.N, false, (0,4), (2,1)⟩
  | 3, 6, 3, 12 => ⟨.J, false, (0,2), (1,4)⟩
  | 3, 6, 10, 8 => ⟨.N, false, (0,2), (1,5)⟩
  | 3, 6, 11, 7 => ⟨.I, false, (0,2), (1,4)⟩
  | 3, 8, 5, 14 => ⟨.J, false, (0,0), (3,5)⟩
  | 3, 9, 7, 2 => ⟨.I, false, (0,0), (1,2)⟩
  | 3, 9, 8, 5 => ⟨.J, false, (0,0), (1,2)⟩
  | 3, 9, 12, 0 => ⟨.N, false, (0,0), (1,3)⟩
  | 3, 10, 6, 8 => ⟨.N, false, (0,3), (1,0)⟩
  | 3, 11, 6, 3 => ⟨.J, false, (0,2), (2,5)⟩
  | 3, 12, 0, 12 => ⟨.J, false, (0,0), (2,1)⟩
  | 3, 12, 2, 7 => ⟨.J, false, (0,4), (3,2)⟩
  | 3, 12, 5, 8 => ⟨.I, true, (0,1), (1,4)⟩
  | 3, 13, 0, 10 => ⟨.J, false, (1,0), (0,2)⟩
  | 3, 13, 5, 3 => ⟨.J, false, (0,4), (1,0)⟩
  | 4, 5, 8, 11 => ⟨.J, false, (0,2), (0,2)⟩
  | 4, 5, 12, 4 => ⟨.N, false, (0,2), (0,3)⟩
  | 4, 5, 13, 3 => ⟨.I, false, (0,2), (0,2)⟩
  | 4, 6, 3, 11 => ⟨.N, false, (0,3), (0,2)⟩
  | 4, 6, 4, 10 => ⟨.I, true, (0,2), (0,2)⟩
  | 4, 6, 10, 4 => ⟨.H, false, (0,2), (0,2)⟩
  | 4, 6, 11, 3 => ⟨.N, false, (0,2), (0,2)⟩
  | 4, 7, 2, 14 => ⟨.J, false, (1,0), (2,5)⟩
  | 4, 9, 8, 1 => ⟨.J, false, (1,0), (2,3)⟩
  | 4, 10, 6, 4 => ⟨.I, true, (0,1), (2,0)⟩
  | 4, 12, 0, 11 => ⟨.I, false, (0,1), (2,0)⟩
  | 4, 12, 2, 3 => ⟨.J, false, (0,2), (0,3)⟩
  | 4, 12, 5, 4 => ⟨.N, false, (0,3), (0,3)⟩
  | _, _, _, _ => ⟨.H, false, (0,0), (0,0)⟩

/-- Reverse switches the two tables. -/
def matchesRow (m : Motion) (s : Fin 8) (f : Row) (i : Symbol) : Prop :=
  if m.reverse then f (m.right i) = m.left (forward m.layout s i)
  else f (m.left (forward m.layout s i)) = m.right i

instance (m : Motion) (s : Fin 8) (f : Row) (i : Symbol) :
    Decidable (matchesRow m s f i) := by unfold matchesRow; infer_instance

def verifies (m : Motion) (R : Fin 8 → Row) :=
  ∀ s : Fin 8, ∃ t : Fin 8, ∀ i : Symbol, matchesRow m s (R t) i

instance (m : Motion) (R : Fin 8 → Row) :
    Decidable (verifies m R) := by unfold verifies; infer_instance

def covered (a : Fin 15) := ∀ b c d : Fin 15,
    costs 0 a + costs 1 b + costs 2 c + costs 3 d = target →
    verifies (move a b c d) (rows a b c d)

instance (a : Fin 15) : Decidable (covered a) := by unfold covered; infer_instance

theorem entry_injective : ∀ (j : Symbol) (k : Fin 6), Function.Injective (entry j k) := by
  unfold Function.Injective
  decide +kernel

theorem find_entry : ∀ (j a b c : Symbol),
    j ≠ a → j ≠ b → j ≠ c → a ≠ b → a ≠ c → b ≠ c →
    ∃ k : Fin 6, entry j k 0 = j ∧ entry j k 1 = a ∧ entry j k 2 = b ∧ entry j k 3 = c := by
  decide +kernel

theorem find_duo : ∀ i j : Fin 6, i ≠ j →
    ∃ k : Fin 15, duo k = (i,j) ∨ duo k = (j,i) := by
  decide +kernel

theorem first_pair : ∀ k : Fin 15, (∀ i : Symbol, select 0 k false i = i) ∨
    (∀ i : Symbol, select 0 k true i = i) → k.val < 5 := by
  decide +kernel

theorem forward_injective (l : Layout) : Function.Injective (forward l) := by
  have h : ∀ s t : Fin 8, (∀ i : Symbol, forward l s i = forward l t i) → s = t := by
    cases l <;> decide +kernel
  exact fun s t he => h s t (congrFun he)

set_option maxHeartbeats 5000000 in
theorem all_cases : ∀ a : Fin 15, a.val < 5 → covered a := by
  decide +kernel

end ConicDetection.Four.Orbit
