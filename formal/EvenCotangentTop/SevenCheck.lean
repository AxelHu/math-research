import EvenCotangentTop.SevenData

/-! A kernel-checked triangular factorization of the selected minor.
Each dot product of a row with a matrix is computed as a sum of
multiples of packed rows. Bounds below justify all digit operations. -/

namespace EvenCotangentTop.Seven

def packed (x : Nat) (ys : Rows) : Nat → Nat
  | 0 => 0
  | n + 1 => packed x ys n + digit x n * ys n

def productTest (i : Nat) : Bool :=
  let left := packed (preRows i) minorRows 48
  let right := packed (lowerRows i) upperRows 48
  every (fun j => digit left j % 7 == digit right j % 7) 48

def entryTest (X : Rows) (i : Nat) : Bool :=
  every (fun j => digit (X i) j ≤ 6) 48

def smallTest (Y : Rows) (i : Nat) : Bool :=
  every (fun j => digit (Y i) j ≤ 6 ∧ (Y i % radix^j) * 512 < radix^j) 48

def triangularTest (i : Nat) : Bool :=
  every (fun j => digit (preRows i) j == 0 && digit (upperRows i) j == 0) i &&
    every (fun j => decide (j ≤ i) || digit (lowerRows i) j == 0) 48

def diagonal (X : Rows) : Nat → Nat
  | 0 => 1
  | n+1 => diagonal X n * digit (X n) n % 7

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

theorem preBound : every (entryTest preRows) 48 = true := by decide +kernel

theorem lowBound : every (entryTest lowerRows) 48 = true := by decide +kernel

theorem minorBound : every (smallTest minorRows) 48 = true := by decide +kernel

theorem upBound : every (smallTest upperRows) 48 = true := by decide +kernel

theorem triangular : every triangularTest 48 = true := by decide +kernel

theorem diagonalCheck : diagonal preRows 48 = 1 ∧
    diagonal lowerRows 48 = 1 ∧ diagonal upperRows 48 = 1 := by decide +kernel

theorem packedCheck : every productTest 48 = true := by decide +kernel

end EvenCotangentTop.Seven
