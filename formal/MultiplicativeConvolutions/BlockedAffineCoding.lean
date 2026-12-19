import MultiplicativeConvolutions.OriginalBlockAlphabet

/-! Blocking is exact on the original affine coding, not a separate
model of independent translations. The grouped code agrees with the
original code and a grouped affine map has the product signed slope. -/
noncomputable section
namespace MultiplicativeConvolutions.BlockedAffineCoding
open Set Filter Topology Finset MeasureTheory MeasureTheory.Measure
open MultiplicativeConvolutions.SeparatedSubsystemCylinders
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.OriginalBlockAlphabet
open MultiplicativeConvolutions.GlobalAnalyticSublevel

variable {m h : ℕ} [NeZero m] {E : Set ℝ}

def wordSimilarity (S : Fin m→Similarity E) : ℕ→(ℕ→Fin m)→Similarity E
  | 0,_=>Similarity.id E
  | n+1,w=>(S (w 0)).comp (wordSimilarity S n (tail w))

omit [NeZero m] in
theorem wordSimilarity_map (S : Fin m→Similarity E) (n : ℕ) (w : ℕ→Fin m) :
    (wordSimilarity S n w).map=wordMap S n w := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih => funext z; simp [wordSimilarity,Similarity.comp,wordMap,ih]

omit [NeZero m] in
theorem wordSimilarity_ratio (C : CodingData E m) (n : ℕ) (w : ℕ→Fin m) :
    0≤(wordSimilarity C.S n w).ratio ∧ (wordSimilarity C.S n w).ratio≤C.β^n := by
  induction n generalizing w with
  | zero => simp [wordSimilarity,Similarity.id]
  | succ n ih =>
    change 0≤(C.S (w 0)).ratio*(wordSimilarity C.S n (tail w)).ratio ∧
      (C.S (w 0)).ratio*(wordSimilarity C.S n (tail w)).ratio≤C.β^(n+1)
    have H := ih (tail w)
    exact ⟨mul_nonneg (C.ratio_bounds _).1 H.1,
      by rw [pow_succ']; exact mul_le_mul (C.ratio_bounds _).2 H.2 H.1 C.β_nonneg⟩

def extendBlock (v : Fin h→Fin m) (j : ℕ) : Fin m :=
  if hj : j<h then v ⟨j,hj⟩ else 0

def blockEquiv (m h : ℕ) : (Fin h→Fin m)≃Fin (Fintype.card (Fin h→Fin m)) :=
  Fintype.equivFin (Fin h→Fin m)

def blockedCoding (C : CodingData E m) (hh : 0<h) : CodingData E (Fintype.card (Fin h→Fin m)) where
  S j := wordSimilarity C.S h (extendBlock ((blockEquiv m h).symm j))
  center := C.center
  center_mem := C.center_mem
  compact := C.compact
  β := C.β^h
  β_nonneg := pow_nonneg C.β_nonneg _
  β_lt_one := pow_lt_one₀ C.β_nonneg C.β_lt_one (Nat.ne_of_gt hh)
  ratio_bounds j := wordSimilarity_ratio C h (extendBlock ((blockEquiv m h).symm j))
  D := C.D
  diameter_bound := C.diameter_bound

def encodedBlocks (w : ℕ→Fin m) (j : ℕ) : Fin (Fintype.card (Fin h→Fin m)) :=
  blockEquiv m h (originalBlocks w j)

omit [NeZero m] in
theorem wordMap_prefix_congr (S : Fin m→Similarity E) {n : ℕ} {u w : ℕ→Fin m}
    (h : ∀ j<n,u j=w j) (z : ℝ) : wordMap S n u z=wordMap S n w z := by
  induction n generalizing u w with
  | zero => rfl
  | succ n ih =>
    rw [wordMap,wordMap,h 0 (Nat.succ_pos _)]
    congr 1
    exact ih (u:=tail u) (w:=tail w) (fun j hj=>h (j+1) (by omega))

omit [NeZero m] in
theorem wordMap_add (S : Fin m→Similarity E) (u v : ℕ) (w : ℕ→Fin m) (z : ℝ) :
    wordMap S (u+v) w z=wordMap S u w (wordMap S v (fun j=>w (u+j)) z) := by
  induction u generalizing w with
  | zero => simp [wordMap]
  | succ u ih =>
    rw [Nat.succ_add,wordMap,wordMap,ih (tail w)]
    have H : (fun j=>tail w (u+j))=(fun j=>w (u+1+j)) := by
      funext j
      unfold tail
      congr 1
      omega
    rw [H]

theorem blocked_wordMap (C : CodingData E m) (hh : 0<h) (w : ℕ→Fin m) (n : ℕ) (z : ℝ) :
    wordMap (blockedCoding C hh).S n (encodedBlocks (h:=h) w) z=wordMap C.S (n*h) w z := by
  induction n generalizing z with
  | zero => simp [wordMap]
  | succ n ih =>
    rw [prefix_end,ih,Nat.succ_mul,wordMap_add]
    congr 1
    change (wordSimilarity C.S h (extendBlock ((blockEquiv m h).symm (encodedBlocks (h:=h) w n)))).map z =
      wordMap C.S h (fun j=>w (n*h+j)) z
    rw [wordSimilarity_map]
    apply wordMap_prefix_congr _ _ _
    intro j hj
    simp [extendBlock,encodedBlocks,originalBlocks,hj]

theorem blocked_code (C : CodingData E m) (hh : 0<h) (w : ℕ→Fin m) :
    (blockedCoding C hh).code (encodedBlocks w) = C.code w := by
  have h1 := (blockedCoding C hh).prefix_tendsto (encodedBlocks w)
  have h2 : Tendsto (fun n=>wordMap C.S (n*h) w C.center) atTop (𝓝 (C.code w)) :=
    (C.prefix_tendsto w).comp (tendsto_atTop_mono (fun n=>Nat.le_mul_of_pos_right n hh) tendsto_id)
  simp_rw [show (blockedCoding C hh).center=C.center from rfl,blocked_wordMap C hh] at h1
  exact tendsto_nhds_unique h1 h2

theorem blocked_map_affine (C : CodingData E m) (t s : Fin m→ℝ)
    (hF : ∀ i z,(C.S i).map z=t i+s i*z) (hh : 0<h)
    (j : Fin (Fintype.card (Fin h→Fin m))) (z : ℝ) :
    let w := extendBlock ((blockEquiv m h).symm j)
    ((blockedCoding C hh).S j).map z =
      wordMap C.S h w 0+prefixSlope s w h*z := by
  intro w
  change (wordSimilarity C.S h w).map z=_
  rw [wordSimilarity_map,prefix_affine C t s hF w h z 0,sub_zero]

end MultiplicativeConvolutions.BlockedAffineCoding
