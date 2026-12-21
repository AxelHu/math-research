import CutOverlaps.HausdorffRate

/-! Independent stationary word draws. A replacement keeps the
first j letters and draws the whole remaining word independently.
Increasing replacement positions yield a product of consecutive
stationary marginals. The construction also works for unordered,
repeated and out of range positions. -/

noncomputable section
open MeasureTheory Set MobiusOverlaps.Cuts
namespace CutOverlaps.Angles

variable {A : Type*} {l : ℕ}

def stitch (l j : ℕ) (z : Word A l × Word A (l-j)) : Word A l :=
  fun i => if hj : i.val < j then z.1 i else z.2 ⟨i.val-j,by omega⟩

def locations (m : ℕ) (pos : ℕ → ℕ) : ℕ → ℤ
  | 0 => m
  | k+1 => ((m+pos k:ℕ):ℤ)

theorem stitch_block (m l j : ℕ) (x y : Path A) :
    block m l (splice ((m+j:ℕ):ℤ) (x,y)) =
      stitch l j (block m l x,block (m+j) (l-j) y) := by
  funext i
  by_cases small : i.val < j
  · have h : (m:ℤ)+i.val < ((m+j:ℕ):ℤ) := by omega
    simp only [block,splice,h,if_true,stitch,small,dif_pos]
  · have h : ¬ (m:ℤ)+i.val < ((m+j:ℕ):ℤ) := by omega
    simp only [block,splice,h,if_false,stitch,small]
    congr 1
    omega

variable [MeasurableSpace A]

theorem stitch_measurable (l j : ℕ) :
    Measurable (stitch (A := A) l j) := by
  refine measurable_pi_lambda _ fun i => ?_
  by_cases h : i.val < j
  · simp only [stitch,dif_pos h]
    exact (measurable_pi_apply i).comp measurable_fst
  · simp only [stitch,dif_neg h]
    exact (measurable_pi_apply _).comp measurable_snd

def marginal (p : Process A) (l : ℕ) := p.law.map (block 0 l)

theorem marginal_at (p : Process A) (m l : ℕ) :
    marginal p l = p.law.map (block m l) := by
  have e : block (A := A) m l = block 0 l ∘ shift m := by
    funext x i
    change x ((m:ℤ)+i.val) = x ((0:ℤ)+i.val+m)
    rw [zero_add,add_comm]
  rw [e,←Measure.map_map (measurable_block _ _) (measurable_shift _),p.stationary]
  rfl

def pieces (p : Process A) (l : ℕ) (pos : ℕ → ℕ) : ℕ → Measure (Word A l)
  | 0 => marginal p l
  | k+1 => ((pieces p l pos k).prod (marginal p (l-pos k))).map (stitch l (pos k))

end CutOverlaps.Angles
