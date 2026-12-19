import PeakFlat.ClockPathBlocks

/-! A finite synchronized word decomposes into the actual consecutive
blocks and an ignored tail. Summing its product of block tests is
precisely the positive finite-kernel recursion. -/
noncomputable section
namespace PeakFlat.BlockExpectation
open Finset
open PeakFlat.ClockPathBlocks PeakFlat.FiniteClockPaths PeakFlat.PositiveBlockTests
variable {S E : Type*}

def takePrefix (m : ℕ) : (n : ℕ)→(Fin (m+n)→E)→(Fin n→E)
  | 0,_ => Fin.elim0
  | n+1,w => Fin.cons (w 0) (takePrefix m n (fun j=>w j.succ))

def dropPrefix (m : ℕ) : (n : ℕ)→(Fin (m+n)→E)→(Fin m→E)
  | 0,w => w
  | n+1,w => dropPrefix m n (fun j=>w j.succ)

theorem takePrefix_join {n m : ℕ} (v : Fin m→E) (w : Fin n→E) :
    takePrefix m n (join v n w)=w := by
  induction n with
  | zero => funext j; exact Fin.elim0 j
  | succ n ih =>
    simp only [takePrefix,join,Fin.cons_zero,Fin.cons_succ,ih]
    funext j
    refine Fin.cases ?_ (fun i=>?_ ) j <;> simp

theorem dropPrefix_join {n m : ℕ} (v : Fin m→E) (w : Fin n→E) :
    dropPrefix m n (join v n w)=v := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [dropPrefix,join,Fin.cons_succ,ih]

theorem join_take_drop {n m : ℕ} (w : Fin (m+n)→E) :
    join (dropPrefix m n w) n (takePrefix m n w)=w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [takePrefix,dropPrefix,join,Fin.cons_zero,Fin.cons_succ,ih]
    funext j
    refine Fin.cases ?_ (fun i=>?_ ) j <;> simp

def horizon (B T : ℕ) : ℕ→ℕ
  | 0 => T
  | n+1 => horizon B T n+B

theorem horizon_length (B T n : ℕ) : horizon B T n=T+n*B := by
  induction n with
  | zero => simp only [horizon,Nat.zero_mul,Nat.add_zero]
  | succ n ih => rw [horizon,ih,Nat.succ_mul,Nat.add_assoc]

def blockProduct (next : S→E→S) (B T : ℕ) (f : ℕ→S→(Fin B→E)→ℝ) :
    ℕ→(n : ℕ)→S→(Fin (horizon B T n)→E)→ℝ
  | _,0,_,_ => 1
  | t,n+1,s,w =>
    let u := takePrefix (horizon B T n) B w
    f t s u * blockProduct next B T f (t+1) n (pathEnd next B s u) (dropPrefix (horizon B T n) B w)

variable [Fintype E]

theorem summed_blockProduct (p : S→E→ℝ) (next : S→E→S) (hP : ∀ s,∑ e,p s e=1)
    (B T : ℕ) (f : ℕ→S→(Fin B→E)→ℝ) (t n : ℕ) (s : S) :
    (∑ w : Fin (horizon B T n)→E,weight p next (horizon B T n) s w*blockProduct next B T f t n s w)=
      testExpectation (fun _ u w=>weight p next B u w) (fun _ u w=>pathEnd next B u w) f t n s := by
  classical
  induction n generalizing t s with
  | zero => simpa only [horizon,blockProduct,testExpectation,mul_one] using weight_sum_one p next hP T s
  | succ n ih =>
    change (∑ w : Fin (horizon B T n+B)→E,weight p next (horizon B T n+B) s w*
      blockProduct next B T f t (n+1) s w)=_
    rw [path_sum_join B (horizon B T n),testExpectation]
    refine Finset.sum_congr rfl (fun v _=>?_ )
    simp only [blockProduct,takePrefix_join,dropPrefix_join,weight_join]
    rw [←ih]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _=>by ring)

omit [Fintype E] in
theorem block_sample_weight_nonneg (p : S→E→ℝ) (next : S→E→S) (hp : ∀ s e,0≤p s e)
    (B : ℕ) (s : S) (w : Fin B→E) : 0≤weight p next B s w :=
  weight_nonneg p next hp B s w

#print axioms summed_blockProduct
end PeakFlat.BlockExpectation
