import CutOverlaps.PacketRows

/-! After dyadic rescaling, centre an actual conditional block at the
mean of its fine cell. The trace identity has the exact factor 4^b. -/

noncomputable section
open Finset
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.Packet

open Transfer
variable {E L K : Type*} [Fintype K] (p : Law E) (f : E → L)
    (i : Fin p.size) (Y : E → Space K)

def shift (u : ℕ) := (2:ℝ)^u • Cell.center p f Y (p.value i)

def offset (u : ℕ) (x : E) :=
  (2:ℝ)^u • (Y x - Cell.center p f Y (p.value i))

def block (u : ℕ) : Law (Space K) :=
  Kernel.push (rowLaw p f i) (fun j => offset p f i Y u (p.value j))

theorem block_value (u : ℕ) (j : Fin (rowLaw p f i).size) :
    (2:ℝ)^u • Y (p.value ((rowLaw p f i).value j)) =
      shift p f i Y u + (block p f i Y u).value j := by
  change _ = shift p f i Y u + offset p f i Y u _
  rw [shift,offset,smul_sub]
  abel

theorem block_live (u : ℕ) :
    localLaw p.mass (row p f i) (block p f i Y u).mass (rowLaw p f i).value :=
  sample_law p.mass _ (row_live p f i)

theorem block_zero (u : ℕ) :
    ∑ j, (block p f i Y u).weight j • (block p f i Y u).value j = 0 := by
  refine (row_mean p f i (offset p f i Y u)).trans ?_
  simp_rw [offset,smul_comm _ ((2:ℝ)^u)]
  rw [←smul_sum]
  simp_rw [smul_sub]
  rw [sum_sub_distrib,←Finset.sum_smul,Cell.fractions,one_smul]
  change (2:ℝ)^u • (Cell.center p f Y (p.value i) - Cell.center p f Y (p.value i)) = _
  rw [sub_self,smul_zero]

def variance (n : ℕ) := Cell.average p f
  (fun x => ((2:ℝ)^n * dist (Cell.center p f Y (p.value i)) (Y x))^2) (p.value i)

theorem block_trace (u b : ℕ) :
    (4:ℝ)^b * (∑ j, (block p f i Y u).weight j * ‖(block p f i Y u).value j‖^2) =
      variance p f i Y (u+b) := by
  have h := row_mean p f i (fun x => ‖offset p f i Y u x‖^2)
  simp only [smul_eq_mul] at h
  refine (congrArg ((4:ℝ)^b * ·) h).trans ?_
  rw [variance,Cell.weights,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [offset,norm_smul,Real.norm_of_nonneg (by positivity),←dist_eq_norm,dist_comm,
    pow_add,show (4:ℝ)^b = ((2:ℝ)^b)^2 from by
      rw [←pow_mul,mul_comm,pow_mul];norm_num]
  ring

def refined (n : ℕ) := ∀ a : Fin p.size, f (p.value a) = f (p.value i) →
  (2:ℝ)^n * dist (Y (p.value a)) (Cell.center p f Y (p.value i)) ≤ extent K

theorem block_width {u b : ℕ} (h : refined p f i Y (u+b))
    (j : Fin (block p f i Y u).size) :
    (2:ℝ)^b * ‖(block p f i Y u).value j‖ ≤ extent K := by
  have width := h _ (row_known p f i j)
  rw [pow_add] at width
  change (2:ℝ)^b * ‖offset p f i Y u (p.value ((rowLaw p f i).value j))‖ ≤ _
  rw [offset,norm_smul,Real.norm_of_nonneg (by positivity),←dist_eq_norm]
  linarith only [width]

theorem refined_of_diameter (n : ℕ)
    (h : ∀ a b, f (p.value a) = f (p.value b) →
      (2:ℝ)^n * dist (Y (p.value a)) (Y (p.value b)) ≤ extent K) :
    refined p f i Y n := by
  intro a eq
  apply (mul_le_mul_of_nonneg_left (Cell.distance p f Y (Y (p.value a)) i)
    (by positivity : 0 ≤ (2:ℝ)^n)).trans
  rw [←Transfer.average_mul]
  refine (Cell.compare p f i _ (fun _ => extent K) ?_).trans_eq (Cell.constant p f i _)
  intro b e
  exact h a b (eq.trans e.symm)

end CutOverlaps.Dictionary.Packet
