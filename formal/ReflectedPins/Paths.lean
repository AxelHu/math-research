import ReflectedPins.Windows
import ReflectedPins.TrimJoint

/-! An unconstrained finite path with an explicit observable error functional. -/

noncomputable section
open Finset Real
open scoped Classical

namespace ReflectedPins


/-- The only restrictions on these arrays are alphabet and order
conditions. All entropy inequalities contribute to the measured error. -/
structure Path (n p : ℕ) where
  active : Finset ℕ
  rank : ℕ → ℕ
  x : ℕ → ℝ
  joint : ℕ → ℝ
  info : ℕ → ℝ
  width : ℕ
  small : width ≤ n
  positive : 0 < width
  grows : Monotone info
  start : ∀ u ∈ active, 1 ≤ u
  stop : ∀ u ∈ active, 2*u ≤ n
  affine : ∀ i, rank i ≤ p
  zero_rank : ∀ i ∈ active, rank i = 0
  spatial_nn : ∀ i, 0 ≤ x i
  joint_nn : ∀ i, 0 ≤ joint i
  joint_upper : ∀ i, joint i ≤ (p:ℝ)+3

namespace Path

variable {n p : ℕ} {q s t : ℝ} (P : Path n p)

def incoming := Sliding.value P.info n P.width (p+1)

def listLoss := ∑ i ∈ range n,
    (max (P.x i-P.incoming i) 0 + max (P.x i-P.rank i) 0)
def jointLoss := ∑ i ∈ range n, max (P.x i+P.joint i-p-2*flag P.active i) 0
def reflected := ∑ u ∈ P.active, ∑ k ∈ Ico 1 u, max (P.incoming k+P.rank (2*u-k)-p) 0
def clipped := ∑ i ∈ range n, max (P.incoming i-p) 0
def changes := 2*(P.info n-P.info 0)/(P.width:ℝ)+((p:ℝ)+1)

def intervalLoss (q : ℝ) (j : ℕ) :=
  max (q*j - ∑ i ∈ range j, P.incoming i)
    (q*((n:ℝ)-j) - ∑ i ∈ Ico j n, P.joint i)

def worst (q : ℝ) := (range (n+1)).sup' (nonempty_range_iff.mpr (Nat.succ_ne_zero _)) (P.intervalLoss q)

def errors (q s t : ℝ) : Finset ℝ :=
  {(p:ℝ)+3, (s-1)*n-(∑ i ∈ range n, P.x i), t*n-(∑ i ∈ range n, P.joint i),
    P.worst q, P.changes, P.clipped, P.listLoss, P.jointLoss, √P.reflected}

theorem present (q s t : ℝ) : P.errors q s t |>.Nonempty :=
  ⟨(p:ℝ)+3,by simp [errors]⟩

def error (q s t : ℝ) := (P.errors q s t).max' (P.present q s t)

theorem at_most {a : ℝ} (h : a ∈ P.errors q s t) : a ≤ P.error q s t := le_max' _ _ h

theorem partial_le (s t : ℝ) {j : ℕ} (hj : j ≤ n) : P.intervalLoss q j ≤ P.error q s t :=
  (show P.intervalLoss q j ≤ P.worst q from le_sup' (P.intervalLoss q)
    (mem_range.mpr (Nat.lt_succ_of_le hj))).trans (P.at_most (by simp [errors]))

theorem size (q s t : ℝ) : (p:ℝ)+3 ≤ P.error q s t := P.at_most (by simp [errors])

def sample (s t : ℝ) (h₀ : 0 ≤ q) (h₁ : q ≤ p) : Sample n p q s t (P.error q s t) where
  active := P.active
  rank := P.rank
  x := P.x
  joint := P.joint
  α := P.incoming
  size := P.size _ _ _
  lower := h₀
  upper := h₁
  start := P.start
  stop := P.stop
  affine := P.affine
  zero_rank := P.zero_rank
  spatial_nn := P.spatial_nn
  incoming_nn := fun i => (Sliding.bounds (n:=n) (ℓ:=P.width) P.grows
    (show 0 ≤ (p:ℝ)+1 by positivity) i).1
  joint_nn := P.joint_nn
  joint_upper := P.joint_upper
  source := by
    rw [add_comm]
    exact sub_le_iff_le_add.mp (P.at_most (by simp [errors]))
  pins := by
    rw [add_comm]
    exact sub_le_iff_le_add.mp (P.at_most (by simp [errors]))
  prefix_bound := by
    intro j hj
    have hh := (max_le_iff.mp (P.partial_le (q:=q) s t hj)).1
    linarith only [hh]
  suffix_bound := by
    intro j hj
    have hh := (max_le_iff.mp (P.partial_le (q:=q) s t hj)).2
    linarith only [hh]
  incoming_clip := (show P.clipped ≤ _ from P.at_most (by simp [errors]))
  variation := (Sliding.variation P.grows (show 0 ≤ (p:ℝ)+1 by positivity) P.small).trans
    (show P.changes ≤ _ from P.at_most (by simp [errors]))
  excess := (show P.listLoss ≤ _ from P.at_most (by simp [errors]))
  budget := (show P.jointLoss ≤ _ from P.at_most (by simp [errors]))
  reflections := by
    have h : √P.reflected ≤ P.error q s t := P.at_most (by simp [errors])
    exact (sqrt_le_iff.mp h).2

end Path

end ReflectedPins
