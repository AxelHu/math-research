import PeakCoeff.Escape.Return

/-! Exact return reward for a full block of odd length. The identity
uses the inverse sums, hence needs no asymptotics or sign assumptions. -/

noncomputable section
namespace PeakEscape
open PeakDigits PeakWindow Real Finset

def gapMap (s n : ℕ) (d : ℝ) := (2*contact s+d)/(s:ℝ)^n
def boundary (s : ℕ) (δ d : ℝ) := branchValue s δ (-contact s) (-contact s-d)
def path (s : ℕ) (d : ℝ) := strand s (2*contact s+d)

theorem path_zero (s : ℕ) (d : ℝ) : path s d 0 = -contact s-d := by
  simp only [path,strand,reference,pow_zero,one_mul,div_one]
  ring

theorem path_end (s : ℕ) (d : ℝ) {n : ℕ} (ho : Odd n) :
    path s d n = -contact s-gapMap s n d := by
  rw [path,strand,reference,ho.neg_one_pow,neg_one_mul,gapMap]

theorem next_reference (s n : ℕ) :
    reference (contact s) (n+1) = -reference (contact s) n := by
  unfold reference
  rw [pow_succ]
  ring

theorem path_step (s n : ℕ) (d : ℝ) :
    path s d (n+1) = reference (contact s) (n+1)+
      (path s d n+reference (contact s) (n+1))/(s:ℝ) := by
  unfold path strand
  rw [next_reference,pow_succ,←div_div]
  ring

variable {s : ℕ} (hs : 3≤s)
include hs

theorem path_sum (δ d : ℝ) (n : ℕ) :
    total δ n (path s d)-(n:ℝ)*mean s δ =
      boundary s δ d-branchValue s δ (-reference (contact s) n) (path s d n) := by
  induction n with
  | zero => simp [total,boundary,reference,path_zero]
  | succ n ih =>
    have hc : cos (reference (contact s) (n+1)) = cos (contact s) := by
      unfold reference
      rcases Nat.even_or_odd (n+1) with h|h
      · rw [h.neg_one_pow,one_mul]
      · rw [h.neg_one_pow,neg_one_mul,cos_neg]
    have hr := recursion hs δ (reference (contact s) (n+1)) (path s d n) hc
    rw [←path_step,candidate,next_reference,neg_neg] at hr
    rw [total,sum_range_succ,←total,Nat.cast_succ,next_reference,neg_neg]
    linarith only [ih,hr]

theorem block_sum (δ d : ℝ) {n : ℕ} (ho : Odd n) :
    total δ n (path s d)-(n:ℝ)*mean s δ =
      reward s δ (gapMap s n d)+boundary s δ d-boundary s δ (gapMap s n d) := by
  rw [path_sum hs,path_end _ _ ho,reference,ho.neg_one_pow,neg_one_mul,neg_neg]
  unfold reward boundary
  ring

theorem fixed_block (δ d : ℝ) {n : ℕ} (ho : Odd n) (hd : gapMap s n d=d) :
    2*mean s δ+2*reward s δ d/(n:ℝ) ≤ average s (-angle s+δ) := by
  have hp : Cycle s n (path s d) :=
    ⟨by rw [path_zero,path_end _ _ ho,hd], fun i _ => strand_step hs _ i⟩
  have h := block_sum hs δ d ho
  rw [hd,add_sub_cancel_right] at h
  have hn : 0<n := ho.pos
  have hn' : (n:ℝ)≠0 := by positivity
  refine le_trans (le_of_eq ?_) (hp.average_bound hs δ hn)
  rw [←h]
  field_simp
  ring

end PeakEscape
