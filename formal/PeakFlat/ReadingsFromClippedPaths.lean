import PeakFlat.BlockExpectation

/-! The reading of each true clipped phase across a whole word equals
the reading of precisely its one contiguous block. The ignored tail
and all other blocks contribute phase one. -/
noncomputable section
namespace PeakFlat.ReadingsFromClippedPaths
open Finset
open PeakFlat.BlockExpectation PeakFlat.ClockPathBlocks PeakFlat.FiniteClockPaths
variable {S E : Type*}

def blockReadings (next : S→E→S) (B T : ℕ) (Y : ℕ→S→(Fin B→E)→ℝ) :
    ℕ→(n : ℕ)→S→(Fin (horizon B T n)→E)→(Fin n→ℝ)
  | _,0,_,_ => Fin.elim0
  | t,n+1,s,w =>
    let u := takePrefix (horizon B T n) B w
    Fin.cons (Y t s u) (blockReadings next B T Y (t+1) n (pathEnd next B s u)
      (dropPrefix (horizon B T n) B w))

theorem blockProduct_eq_product (next : S→E→S) (B T : ℕ) (Y : ℕ→S→(Fin B→E)→ℝ) (f : ℝ→ℝ)
    (t n : ℕ) (s : S) (w : Fin (horizon B T n)→E) :
    blockProduct next B T (fun i x w=>f (Y i x w)) t n s w=
      ∏ j,f (blockReadings next B T Y t n s w j) := by
  induction n generalizing t s with
  | zero => simp only [blockProduct,Finset.univ_eq_empty,Finset.prod_empty]
  | succ n ih =>
    rw [blockProduct,Fin.prod_univ_succ]
    simp only [blockReadings,Fin.cons_zero,Fin.cons_succ,ih]

theorem pathProduct_agrees {M : Type*} [Monoid M] (next : S→E→S) (L A : ℕ→S→E→M)
    (t n : ℕ) (s : S) (w : Fin n→E) (h : ∀ i∈Set.Ico t (t+n),L i=A i) :
    pathProduct next L t n s w=pathProduct next A t n s w := by
  induction n generalizing t s with
  | zero => rfl
  | succ n ih =>
    rw [pathProduct,pathProduct,h t ⟨le_rfl,by omega⟩]
    congr 1
    exact ih _ _ _ (fun i hi=>h i ⟨(Nat.le_succ t).trans hi.1,by
      have H := hi.2
      omega⟩)

theorem pathProduct_all_one {M : Type*} [Monoid M] (next : S→E→S)
    (t n : ℕ) (s : S) (w : Fin n→E) :
    pathProduct next (fun _ _ _=>(1:M)) t n s w=1 := by
  induction n generalizing t s with
  | zero => rfl
  | succ n ih => simp only [pathProduct,one_mul,ih]

def clip (B : ℕ) (L : ℕ→ℕ→S→E→ℂ) (j i : ℕ) (s : S) (e : E) :=
  if i∈Set.Ico (j*B) ((j+1)*B) then L j i s e else 1

theorem clip_path_own_block (next : S→E→S) (B : ℕ) (L : ℕ→ℕ→S→E→ℂ)
    (t : ℕ) (s : S) (w : Fin B→E) :
    pathProduct next (clip B L t) (t*B) B s w=pathProduct next (L t) (t*B) B s w := by
  refine pathProduct_agrees _ _ _ _ _ _ _ (fun i hi=>?_ )
  funext x e
  unfold clip
  apply if_pos
  rwa [Nat.succ_mul]

theorem clip_path_later (next : S→E→S) (B : ℕ) (L : ℕ→ℕ→S→E→ℂ)
    {j a n : ℕ} (h : (j+1)*B≤a) (s : S) (w : Fin n→E) :
    pathProduct next (clip B L j) a n s w=1 := by
  rw [←pathProduct_all_one next a n s w]
  refine pathProduct_agrees _ _ _ _ _ _ _ (fun i hi=>?_ )
  funext x e
  have hh := h.trans hi.1
  exact if_neg (fun hI=>not_lt_of_ge hh hI.2)

theorem clip_path_earlier (next : S→E→S) (B : ℕ) (L : ℕ→ℕ→S→E→ℂ)
    {j a n : ℕ} (h : a+n≤j*B) (s : S) (w : Fin n→E) :
    pathProduct next (clip B L j) a n s w=1 := by
  rw [←pathProduct_all_one next a n s w]
  refine pathProduct_agrees _ _ _ _ _ _ _ (fun i hi=>?_ )
  funext x e
  have hh := hi.2.trans_le h
  exact if_neg (fun hI=>not_le_of_gt hh hI.1)

theorem actual_clipped_block_reading (next : S→E→S) (B T : ℕ) (L : ℕ→ℕ→S→E→ℂ)
    (t n : ℕ) (s : S) (w : Fin (horizon B T n)→E) (j : Fin n) :
    (pathProduct next (clip B L (t+j)) (t*B) (horizon B T n) s w).re =
      blockReadings next B T (fun k x v=>(pathProduct next (L k) (k*B) B x v).re) t n s w j := by
  induction n generalizing t s with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    let u := takePrefix (horizon B T n) B w
    let v := dropPrefix (horizon B T n) B w
    have hW : join v B u=w := join_take_drop w
    have hStep : t*B+B=(t+1)*B := (Nat.succ_mul t B).symm
    refine Fin.cases ?_ (fun i=>?_ ) j
    · simp only [Fin.val_zero,Nat.add_zero,blockReadings,Fin.cons_zero]
      conv_lhs => rw [←hW]
      change (pathProduct next (clip B L t) (t*B) (horizon B T n+B) s (join v B u)).re=_
      rw [pathProduct_join,clip_path_own_block,clip_path_later next B L hStep.ge,mul_one]
    · simp only [Fin.val_succ,blockReadings,Fin.cons_succ]
      rw [show t+((i:ℕ)+1)=t+1+i by omega]
      conv_lhs => rw [←hW]
      change (pathProduct next (clip B L (t+1+i)) (t*B) (horizon B T n+B) s (join v B u)).re=_
      rw [pathProduct_join,clip_path_earlier next B L (hStep.trans_le (Nat.mul_le_mul_right B (by omega))),one_mul,hStep]
      exact ih _ _ _ i

#print axioms blockProduct_eq_product
#print axioms actual_clipped_block_reading
end PeakFlat.ReadingsFromClippedPaths
