import SeparatedIndicators.Dirichlet

/-!
The discrete minimizer with a central constant interval.
At each end the profile is quadratic. If the two contacts
coincide, the resulting second difference is doubled.
-/

noncomputable section
namespace SeparatedIndicators.Obstacle

def dropAt (δ p : ℝ) (a : ℕ) : ℝ := δ*a*(a-1)/2+p*a

def edge (δ p : ℝ) (m i : ℕ) := dropAt δ p (m-i)
def bending (δ p : ℝ) (m i : ℕ) := if i < m then δ else if i = m then p else 0

def flat (n m : ℕ) (δ h p : ℝ) (i : ℕ) :=
  h-edge δ p m i-edge δ p m (n-i)

theorem edge_zero {i m : ℕ} (δ p : ℝ) (h : m ≤ i) : edge δ p m i = 0 := by
  simp [edge,Nat.sub_eq_zero_of_le h,dropAt]

theorem edge_pos {δ p : ℝ} (hd : 0 ≤ δ) (hp : 0 ≤ p) (m i : ℕ) :
    0 ≤ edge δ p m i := by
  unfold edge dropAt
  by_cases h : m-i = 0
  · simp [h]
  · have hu : (1:ℝ) ≤ ↑(m-i : ℕ) := by exact_mod_cast (show 1 ≤ m-i by omega)
    exact add_nonneg (div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hu))
      (by norm_num)) (by positivity)

theorem edge_bending (δ p : ℝ) {m i : ℕ} (hi : 0 < i) :
    edge δ p m (i-1)-2*edge δ p m i+edge δ p m (i+1) = bending δ p m i := by
  rcases lt_trichotomy i m with h|h|h
  · rw [bending,if_pos h]
    unfold edge
    rw [show m-(i-1) = m-(i+1)+2 by omega,show m-i = m-(i+1)+1 by omega]
    unfold dropAt
    push_cast
    ring
  · subst i
    rw [edge_zero δ p (le_refl m),edge_zero δ p (Nat.le_succ m),edge,
      show m-(m-1)=1 by omega]
    simp [dropAt,bending]
  · rw [edge_zero δ p (by omega),edge_zero δ p h.le,edge_zero δ p (by omega)]
    simp [bending,h.not_gt,h.ne']

theorem flat_bending (δ h p : ℝ) {n m i : ℕ} (hi : 0 < i) (hu : i < n) :
    laplace (flat n m δ h p) i = bending δ p m i+bending δ p m (n-i) := by
  unfold laplace flat
  rw [← edge_bending δ p hi,← edge_bending δ p (show 0 < n-i by omega),
      show n-(i-1) = n-i+1 by omega,show n-(i+1) = n-i-1 by omega]
  ring

theorem flat_minimum {n m : ℕ} {δ h p : ℝ} {v : ℕ → ℝ}
    (hw : 2*m ≤ n) (hd : 0 ≤ δ) (hc : p ≤ δ)
    (hj : 2*m = n → 2*p ≤ δ) (he : dropAt δ p m = h)
    (hv0 : v 0 = 0) (hvn : v n = 0) (hv : ∀ i ≤ n, v i ≤ h) :
    action n δ h (flat n m δ h p) ≤ action n δ h v := by
  have hf0 : flat n m δ h p 0 = 0 := by
    rw [flat,Nat.sub_zero,edge_zero δ p (show m ≤ n by omega),edge,Nat.sub_zero,he]
    ring
  have hfn : flat n m δ h p n = 0 := by
    rw [flat,Nat.sub_self,edge_zero δ p (show m ≤ n by omega),edge,Nat.sub_zero,he]
    ring
  refine (le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ => sq_nonneg _))).trans
    (action_minimum hf0 hfn hv0 hvn hv ?_)
  intro i hi hu
  rw [flat_bending δ h p hi hu]
  by_cases hl : i < m
  · left
    simp [bending,hl,show ¬n-i < m by omega,show n-i ≠ m by omega]
  by_cases hr : n-i < m
  · left
    simp [bending,hr,hl,show i ≠ m by omega]
  right
  constructor
  · rw [flat,edge_zero δ p (by omega),edge_zero δ p (by omega)]
    ring
  · simp only [bending,if_neg hl,if_neg hr]
    split <;> split
    · exact (by linarith only [hj (by omega)])
    · linarith only [hc]
    · linarith only [hc]
    · linarith only [hd]

end SeparatedIndicators.Obstacle
