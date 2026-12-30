module
public import Splitting.Euler

/-!
# Dual norms of all linear pieces of the block rank
-/

@[expose] public section

namespace PhasePrices.Splitting
noncomputable section


def dotPair (x y : Weight) : ℤ := x.1*y.1 + x.2*y.2

def corner (i : Fin 3) : Weight :=
  if i = 0 then (0,0) else if i = 1 then (1,0) else (0,1)

structure Four where
  a : Weight
  b : Weight
  c : Weight
  d : Weight

namespace Four

def q (x : Four) := form x.a x.b x.c x.d

def pairing (l x : Four) :=
  dotPair l.a x.a + dotPair l.b x.b + dotPair l.c x.c + dotPair l.d x.d

def piece (i j k m n : Fin 3) : Four :=
  ⟨corner i - corner j, corner i - corner k, corner i - corner m, corner i - corner n⟩

/-- The inverse of the symmetric Euler matrix on four factors. -/
def dual (l : Four) : Four :=
  let (a,b) := l.a
  let (c,d) := l.b
  let (e,f) := l.c
  let (g,h) := l.d
  ⟨(2*a + b - d - e - f - g, a + 2*b + c - f - g - h),
   (b + 2*c + d - f - g - h, -a + c + 2*d + e - h),
   (-a + d + 2*e + f - h, -a - b - c + e + 2*f + g),
   (-a - b - c + f + 2*g + h, -b - c - d - e + g + 2*h)⟩

/-- Three times the inverse of the leading six-by-six matrix. -/
def dualThree (l : Four) : Four :=
  let (a,b) := l.a
  let (c,d) := l.b
  let (e,f) := l.c
  ⟨(4*a + 2*b - c - 2*d - 2*e - f, 2*a + 4*b + c - d - e - 2*f),
   (-a + b + 4*c + 2*d - e - 2*f, -2*a - b + 2*c + 4*d + e - f),
   (-2*a - b - c + d + 4*e + 2*f, -a - 2*b - 2*c - d + 2*e + 4*f),
   0⟩

def evenPair (x : Weight) := x.1 % 2 = 0 ∧ x.2 % 2 = 0

instance (x : Weight) : Decidable (evenPair x) := by unfold evenPair; infer_instance

def evenEntries (x : Four) := evenPair x.a ∧ evenPair x.b ∧ evenPair x.c ∧ evenPair x.d

instance (x : Four) : Decidable (evenEntries x) := by unfold evenEntries; infer_instance

set_option maxHeartbeats 2000000 in
theorem dual_table : ∀ i j k m n : Fin 3,
    let y := (piece i j k m n).dual
    y.q ≤ 4 ∧ (y.q = 4 → ¬ y.evenEntries) := by
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem dual_three_table : ∀ i j k m : Fin 3, (piece i j k m i).dualThree.q ≤ 15 := by
  decide +kernel

end Four

end
end PhasePrices.Splitting
