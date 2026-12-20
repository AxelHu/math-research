import SliceOscillations.Certified.Data

/-! The finite graph in the appendix. A vertex is named by an integer grid
cell in its slope interval. A successor may use any whole grid cell in the
current integer enclosure. This implements positive-length intersections. -/

namespace QuarterSlices.Graph

open SliceOscillations.Certified Tree

def P : ℕ := 431024522450040081719786159237660997058560000000

def bottom : ℕ := P^93

theorem pos : 0 < P := by decide

theorem base_pos : 0 < bottom := pow_pos pos _

inductive Scores
  | datum (n h : ℕ)
  | fork (cut : ℤ) (l r : Scores)

def Scores.weight : Scores → ℤ → ℕ
  | .datum n h, _ => n^83 * P^h
  | .fork c l r, k => if k < c then l.weight k else r.weight k

def decorate (s : Scores) : Table → Table
  | .leaf e => .leaf {e with potential := P * s.weight e.low}
  | .fork c l r => .fork c (decorate s l) (decorate s r)

def good (s : Scores) : Table → Bool
  | .leaf e =>
    let w := s.weight e.low
    decide (bottom ≤ w ∧ w ≤ 11^83 * bottom) &&
      Tree.enough e.low e.high (15 * (e.capacity^83 * w)) (decorate s Data.chart)
  | .fork _ a b => good s a && good s b

def atCell (i : ℤ) : Table → Entry
  | .leaf e => e
  | .fork c a b => if i < c then atCell i a else atCell i b

def cell (i : ℤ) := atCell i Data.chart

def edge (i j : ℤ) : Bool := decide ((cell i).low ≤ j ∧ j < (cell i).high)

def edgeWeight (s : Scores) (i : ℤ) := s.weight (cell i).low

theorem target {t : Table} {s : Scores} {i l h : ℤ} {r : ℕ}
    (ok : Tree.enough l h r (decorate s t)) (lo : l ≤ i) (hi : i < h) :
    r ≤ 15 * (P * s.weight (atCell i t).low) := by
  induction t with
  | leaf e => exact of_decide_eq_true ok
  | fork c a b ih jh =>
    rw [decorate,Tree.enough] at ok
    rw [atCell]
    split at ok
    next e => rw [if_pos (hi.trans_le e)]; exact ih ok
    split at ok
    next e => rw [if_neg (not_lt.mpr (e.trans lo))]; exact jh ok
    rw [Bool.and_eq_true] at ok
    obtain ⟨p,q⟩ := ok
    split
    · exact ih p
    exact jh q

theorem source {t : Table} {s : Scores} (ok : good s t) (i : ℤ) :
    let e := atCell i t
    let w := s.weight e.low
    (bottom ≤ w ∧ w ≤ 11^83 * bottom) ∧
    Tree.enough e.low e.high (15 * (e.capacity^83 * w)) (decorate s Data.chart) := by
  induction t with
  | leaf e =>
    rw [good] at ok
    simp only [Bool.and_eq_true] at ok
    obtain ⟨p,q⟩ := ok
    exact ⟨of_decide_eq_true p,q⟩
  | fork c a b ih jh =>
    rw [good,Bool.and_eq_true] at ok
    simp only [atCell]
    split
    · exact ih ok.1
    exact jh ok.2

theorem transition {s : Scores} (ok : good s Data.chart) {i j : ℤ}
    (e : edge i j) :
    (cell i).capacity^83 * edgeWeight s i ≤ P * edgeWeight s j := by
  obtain ⟨l,r⟩ := of_decide_eq_true e
  have u := target (source ok i).2 l r
  exact Nat.le_of_mul_le_mul_left u (by decide)

inductive Walk : ℤ → ℕ → ℤ → ℕ → Prop
  | nil (i : ℤ) : Walk i 0 i 1
  | step {i j k : ℤ} {n m : ℕ} (e : edge i j) (tail : Walk j n k m) :
      Walk i (n+1) k ((cell i).capacity * m)

theorem Walk.chain {i j k : ℤ} {n m u v : ℕ}
    (x : Walk i n j u) (y : Walk j m k v) : Walk i (n+m) k (u*v) := by
  induction x with
  | nil => simpa using y
  | step e _ ih =>
    rw [Nat.succ_add,mul_assoc]
    exact .step e (ih y)

theorem Walk.weighted {s : Scores} (ok : good s Data.chart) {i j : ℤ} {n m : ℕ}
    (w : Walk i n j m) : m^83 * edgeWeight s i ≤ P^n * edgeWeight s j := by
  induction w with
  | nil => simp
  | @step i j k n m e _ ih =>
    calc
      _ = m^83 * ((cell i).capacity^83 * edgeWeight s i) := by rw [mul_pow]; ring
      _ ≤ m^83 * (P * edgeWeight s j) := Nat.mul_le_mul_left _ (transition ok e)
      _ = P * (m^83 * edgeWeight s j) := by ring
      _ ≤ P * (P^n * edgeWeight s k) := Nat.mul_le_mul_left _ ih
      _ = _ := by rw [pow_succ]; ring

theorem Walk.upper {s : Scores} (ok : good s Data.chart) {i j : ℤ} {n m : ℕ}
    (w : Walk i n j m) : m^83 ≤ 11^83 * P^n := by
  apply Nat.le_of_mul_le_mul_right _ base_pos
  calc
    _ ≤ m^83 * edgeWeight s i := Nat.mul_le_mul_left _ (source ok i).1.1
    _ ≤ P^n * edgeWeight s j := w.weighted ok
    _ ≤ P^n * (11^83 * bottom) := Nat.mul_le_mul_left _ (source ok j).1.2
    _ = _ := by ring

def legal (i : ℤ) : List ℤ → Bool
  | [] => true
  | j :: js => edge i j && legal j js

def finish (i : ℤ) : List ℤ → ℤ
  | [] => i
  | j :: js => finish j js

def cost (i : ℤ) : List ℤ → ℕ
  | [] => 1
  | j :: js => (cell i).capacity * cost j js

theorem realizes {i : ℤ} {js : List ℤ} (h : legal i js) :
    Walk i js.length (finish i js) (cost i js) := by
  induction js generalizing i with
  | nil => exact .nil i
  | cons j js ih =>
    rw [legal,Bool.and_eq_true] at h
    exact .step h.1 (ih h.2)

theorem repeats {a : ℤ} (cycle : Walk a 83 a P) (k : ℕ) :
    Walk a (83*k) a (P^k) := by
  induction k with
  | zero => simp; exact .nil a
  | succ k ih =>
    rw [Nat.mul_succ,pow_succ]
    exact ih.chain cycle

end QuarterSlices.Graph
