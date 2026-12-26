import CutOverlaps.JunctionRecutting
import CutOverlaps.JunctionSeparation

/-! Remove a trivial summand from each row numbered at least r. This realizes
every dimension strictly above c(q-1), without a Fourier decomposition. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Sharp
open CutOverlaps.History.Tail

namespace Flat

variable {q c r : ℕ} [NeZero q]

abbrev Axis (q c : ℕ) := EuclideanSpace ℝ (Fin c × Fin q)
abbrev Bad (c r : ℕ) := {j : Fin c // r ≤ j.val}

def totals (q c r : ℕ) : Axis q c →ₗ[ℝ] (Bad c r → ℝ) where
  toFun x j := ∑ s : Fin q, x (j.val,s)
  map_add' x y := by ext; simp [Finset.sum_add_distrib]
  map_smul' a x := by ext; simp [Finset.mul_sum]

abbrev space (q c r : ℕ) := LinearMap.ker (totals q c r)

theorem onto (q c r : ℕ) [NeZero q] : Function.Surjective (totals q c r) := by
  intro y
  let x : Axis q c := WithLp.toLp 2 (fun i =>
    if h : r ≤ i.1.val then if i.2 = 0 then y ⟨i.1,h⟩ else 0 else 0)
  refine ⟨x,?_⟩
  ext j
  change (∑ s : Fin q, x (j.val,s)) = y j
  simp [x,j.property]

def count_equiv (h : r ≤ c) : Bad c r ≃ Fin (c-r) where
  toFun j := ⟨j.val.val-r,by have := j.val.isLt; omega⟩
  invFun k := ⟨⟨k.val+r,by have := k.isLt; omega⟩,Nat.le_add_left _ _⟩
  left_inv j := by
    apply Subtype.ext
    apply Fin.ext
    exact Nat.sub_add_cancel j.property
  right_inv k := by apply Fin.ext; exact Nat.add_sub_cancel _ _

theorem rank (h : r ≤ c) :
    Module.finrank ℝ (space q c r) + (c-r) = c*q := by
  have a := LinearMap.finrank_range_add_finrank_ker (totals q c r)
  rw [LinearMap.range_eq_top.mpr (onto q c r),finrank_top,
    Module.finrank_pi,Fintype.card_congr (count_equiv h),Fintype.card_fin,
    finrank_euclideanSpace,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at a
  rw [add_comm]
  exact a

end Flat
end CutOverlaps.History.Junction.Sharp
end

/-! The Lyapunov exponent is fixed throughout both approximating sequences. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Sharp
open CutOverlaps.History.Tail

variable {q c B : ℕ} [NeZero q] [NeZero c]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Frame

def exponent (B : ℕ) := -Real.log (ratio B)

theorem exponent_pos (pB : 0 < B) : 0 < exponent B :=
  neg_pos.mpr (Real.log_neg (ratio_pos pB) (ratio_small B))

theorem exp_scale (pB : 0 < B) (n : ℕ) :
    Real.exp (-(n * exponent B)) = ratio B ^ n := by
  rw [exponent,mul_neg,neg_neg,Real.exp_nat_mul,Real.exp_log (ratio_pos pB)]

variable (F : Frame q c E) (pB : 0 < B)

omit [NeZero c] in
theorem factor (w : List (Mark q c B)) :
    Trip.factor (F.input pB).r w = ratio B ^ w.length := by
  induction w with
  | nil => simp [Trip.factor]
  | cons u w ih =>
    rw [List.length_cons,pow_succ',←ih]
    rfl

variable [FiniteDimensional ℝ E]

theorem tail {R : ℝ} (h : ∀ x, ‖(F.input pB).Y x‖ ≤ R)
    (x : Path (Mark q c B)) (n : ℕ) :
    dist ((F.input pB).Y x) (points (F.input pB).f (chunk n x) 0) ≤
      R * Real.exp (-(n * exponent B)) := by
  rw [(F.input pB).coded.iterate x n,(F.input pB).word_dist,dist_zero_right,
    F.factor pB,length_chunk,exp_scale pB,mul_comm R]
  exact mul_le_mul_of_nonneg_left (h _) (pow_nonneg (ratio_pos pB).le n)

variable [MeasurableSpace E] [BorelSpace E]

theorem chi (p : Law (Mark q c B)) : Trip.chi p (F.input pB).system.ρ = exponent B := by
  change (∫ _ : Path (Mark q c B), exponent B ∂p.μ) = _
  rw [integral_const,probReal_univ,one_smul]

end Frame
end CutOverlaps.History.Junction.Sharp
end

/-! The cyclic action restricts to the subspace of vanishing bad-row sums. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Sharp
open CutOverlaps.History.Tail

namespace Flat
variable {q c r : ℕ} [NeZero q]

def subRight (s : Fin q) : Fin q ≃ Fin q where
  toFun t := t-s
  invFun t := t+s
  left_inv t := sub_add_cancel t s
  right_inv t := add_sub_cancel_right t s

def rotate (s : Fin q) (x : Axis q c) : Axis q c :=
  WithLp.toLp 2 (fun i => x (i.1,i.2-s))

omit [NeZero q] in
theorem rotate_at (s t : Fin q) (x : Axis q c) (j : Fin c) :
    rotate s x (j,t) = x (j,t-s) := rfl

theorem rotate_norm (s : Fin q) (x : Axis q c) : ‖rotate s x‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
  exact congrArg Real.sqrt
    ((Equiv.prodCongr (Equiv.refl (Fin c)) (subRight s)).sum_comp
      (fun i => ‖x i‖^2))

theorem rotate_mem (s : Fin q) (x : space q c r) :
    rotate s x.val ∈ space q c r := by
  apply LinearMap.mem_ker.mpr
  ext j
  exact ((subRight s).sum_comp (fun t => x.val (j.val,t))).trans
    (congrFun (LinearMap.mem_ker.mp x.property) j)

theorem rotate_zero (x : Axis q c) : rotate 0 x = x := by
  ext ⟨j,t⟩
  rw [rotate_at,sub_zero]

theorem rotate_add (s t : Fin q) (x : Axis q c) :
    rotate (s+t) x = rotate s (rotate t x) := by
  ext ⟨j,u⟩
  rw [rotate_at,rotate_at,rotate_at,sub_add_eq_sub_sub]

def turn (s : Fin q) : space q c r ≃ₗᵢ[ℝ] space q c r where
  toFun x := ⟨rotate s x.val,rotate_mem s x⟩
  invFun x := ⟨rotate (-s) x.val,rotate_mem (-s) x⟩
  left_inv x := by
    apply Subtype.ext
    exact (rotate_add (-s) s x.val).symm.trans (by rw [neg_add_cancel,rotate_zero])
  right_inv x := by
    apply Subtype.ext
    exact (rotate_add s (-s) x.val).symm.trans (by rw [add_neg_cancel,rotate_zero])
  map_add' x y := by
    apply Subtype.ext
    ext ⟨j,u⟩
    rfl
  map_smul' a x := by
    apply Subtype.ext
    ext ⟨j,u⟩
    rfl
  norm_map' x := rotate_norm s x.val

theorem unit : turn (c := c) (r := r) (0:Fin q) = 1 := by
  apply LinearIsometryEquiv.ext
  intro x
  exact Subtype.ext (rotate_zero x.val)

theorem add (s t : Fin q) :
    turn (c := c) (r := r) (s+t) = turn s * turn t := by
  apply LinearIsometryEquiv.ext
  intro x
  exact Subtype.ext (rotate_add s t x.val)

end Flat
end CutOverlaps.History.Junction.Sharp
end

/-! A state count below the allowed maximum is enough for sharpness.
With c = ceil(d/m), q = ceil(d/c), every row needs dimension q or q-1. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Sharp
open CutOverlaps.History.Tail

theorem rows {d m : ℕ} (hd : 0 < d) (hm : 0 < m) :
    ∃ q c r : ℕ, 0 < q ∧ q ≤ m ∧ 0 < c ∧ c = ⌈(d:ℝ)/m⌉₊ ∧
      r ≤ c ∧ (q = 1 → r = c) ∧ d + (c-r) = c*q := by
  let c := ⌈(d:ℝ)/m⌉₊
  have pc : 0 < c := Nat.ceil_pos.mpr (by positivity)
  have dc : d ≤ c*m := by
    have t : (d:ℝ)/m ≤ c := Nat.le_ceil _
    exact_mod_cast (div_le_iff₀ (by positivity : (0:ℝ) < m)).mp t
  have cd : c ≤ d := by
    apply Nat.ceil_le.mpr
    apply (div_le_iff₀ (by positivity : (0:ℝ) < m)).mpr
    exact_mod_cast Nat.le_mul_of_pos_right d hm
  let q := ⌈(d:ℝ)/c⌉₊
  have pq : 0 < q := Nat.ceil_pos.mpr (by positivity)
  have qm : q ≤ m := by
    apply Nat.ceil_le.mpr
    apply (div_le_iff₀ (by positivity : (0:ℝ) < c)).mpr
    rw [mul_comm]
    exact_mod_cast dc
  have dq : d ≤ c*q := by
    have t : (d:ℝ)/c ≤ q := Nat.le_ceil _
    rw [mul_comm]
    exact_mod_cast (div_le_iff₀ (by positivity : (0:ℝ) < c)).mp t
  have short : c*(q-1) < d := by
    have t : ((q-1:ℕ):ℝ) < (d:ℝ)/c := Nat.lt_ceil.mp (show q-1 < q by omega)
    rw [mul_comm]
    exact_mod_cast (lt_div_iff₀ (by positivity : (0:ℝ) < c)).mp t
  rw [Nat.mul_sub,Nat.mul_one] at short
  refine ⟨q,c,c-(c*q-d),pq,qm,pc,rfl,Nat.sub_le _ _,?_,by omega⟩
  intro e
  rw [e,mul_one,Nat.sub_eq_zero_of_le cd,Nat.sub_zero]

end CutOverlaps.History.Junction.Sharp
end

/-! The projection to vanishing row totals sends each coordinate basis
vector to its mean-zero part in a bad row and leaves other rows fixed. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Sharp
open CutOverlaps.History.Tail

namespace Flat
variable {q c r : ℕ} [NeZero q]

def avg (q r : ℕ) (j : Fin c) : ℝ :=
  if r ≤ j.val then (q:ℝ)⁻¹ else 0

def spike (r : ℕ) (s : Fin q) (j : Fin c) : Axis q c :=
  WithLp.toLp 2 (fun i => if i.1 = j then (if i.2 = s then 1 else 0) - avg q r j else 0)

theorem spike_mem (r : ℕ) (s : Fin q) (j : Fin c) : spike r s j ∈ space q c r := by
  apply LinearMap.mem_ker.mpr
  ext k
  change (∑ t : Fin q, spike r s j (k.val,t)) = 0
  by_cases e : k.val = j
  · subst j
    have hq : (q:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
    simp [spike,avg,k.property,Finset.sum_sub_distrib,hq]
  simp [spike,e]

def axis (r : ℕ) (s : Fin q) (j : Fin c) : space q c r := ⟨spike r s j,spike_mem r s j⟩

def read (r : ℕ) (j : Fin c) (t : Fin q) : space q c r →ₗ[ℝ] ℝ where
  toFun x := x.val (j,t)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

theorem entry (j k : Fin c) (s t : Fin q) :
    read r j t (axis r s k) =
      if j = k then (if t=s then 1 else 0) - avg q r k else 0 := rfl

theorem equivariant (s t : Fin q) (j : Fin c) : turn s (axis r t j) = axis r (s+t) j := by
  apply Subtype.ext
  ext ⟨k,u⟩
  change spike r t j (k,u-s) = spike r (s+t) j (k,u)
  simp [spike,sub_eq_iff_eq_add,add_comm]

theorem reconstruct (x : space q c r) :
    (∑ k : Fin c, ∑ s : Fin q, x.val (k,s) • axis r s k) = x := by
  apply Subtype.ext
  ext ⟨j,t⟩
  change read r j t _ = x.val (j,t)
  simp only [map_sum,map_smul,smul_eq_mul,entry]
  rw [Finset.sum_eq_single j]
  · simp only [if_true,mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul]
    rw [show (∑ s : Fin q, x.val (j,s)) * avg q r j = 0 by
      by_cases h : r ≤ j.val
      · have z : (∑ s : Fin q, x.val (j,s)) = 0 :=
          congrFun (LinearMap.mem_ker.mp x.property) (⟨j,h⟩ : Bad c r)
        rw [z,zero_mul]
      simp [avg,h]]
    simp
  · intro k _ h
    simp [Ne.symm h]
  simp

theorem span (W : Submodule ℝ (space q c r)) (h : ∀ s j, axis r s j ∈ W) : W = ⊤ := by
  apply top_unique
  intro x _
  rw [←reconstruct x]
  exact W.sum_mem fun k _ => W.sum_mem fun s _ => W.smul_mem _ (h s k)

end Flat
end CutOverlaps.History.Junction.Sharp
end

/-! Exact transport on every tape. After telescoping the rotations, a
letter points along the initial frame shifted by the current noise. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Sharp
open CutOverlaps.History.Tail

variable {q c B : ℕ} [NeZero q] [NeZero c]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Frame
variable (F : Frame q c E)

def atom (s : Fin q) (x : Mark q c B) : E :=
  digit x.2 • F.v (s+x.1.2.1) x.1.2.2

omit [NeZero c] in
theorem transport (pB : 0 < B) (x : Path (Mark q c B)) (i : ℕ) :
    (F.U (state (x 0)) * (F.U (state (x i)))⁻¹)
      ((F.input pB).b (visible x i)) = F.atom (state (x 0)) (x i) := by
  rw [←F.sub]
  change F.U (state (x 0) - state (x i)) (digit (x i).2 •
    F.v (state (x i) + (x i).1.2.1) (x i).1.2.2) = _
  rw [map_smul,F.perm,←add_assoc,sub_add_cancel]
  rfl

omit [NeZero c] in
theorem expansion (pB : 0 < B) (x : Path (Mark q c B)) (n : ℕ) :
    points (F.input pB).f (chunk n (visible x)) 0 =
      ∑ i : Fin n, ratio B ^ i.val • F.atom (state (x 0)) (x i.val) := by
  let T := fun i : ℕ => F.U (state (x i))
  have h (i : ℕ) (_ : i < n) : (F.input pB).U (visible x i) = T i * (T (i+1))⁻¹ := by
    rw [show T (i+1) = F.U (state (x (i+1))) by simp only [T,Nat.cast_succ]]
    exact F.sub _ _
  rw [Peel.expand _ (r := ratio B) (fun _ => rfl) _ T h,map_zero,smul_zero,add_zero]
  apply Finset.sum_congr rfl
  intro i _
  rw [show T 0 = F.U (state (x 0)) by simp [T]]
  exact congrArg (fun y => ratio B ^ i.val • y) (F.transport pB x i.val)

end Frame
end CutOverlaps.History.Junction.Sharp
end

/-! Every projected coordinate spike has exactly one positive entry. It
follows that the state, the row and the positive digit are all recoverable
from the translation alone. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Sharp
open CutOverlaps.History.Tail

namespace Flat
variable {q c r : ℕ} [NeZero q]

theorem avg_bounds (h : q = 1 → r = c) (j : Fin c) :
    0 ≤ avg q r j ∧ avg q r j < 1 := by
  unfold avg
  split
  next bad =>
    have high : 1 < q := by
      have neq : q ≠ 1 := fun e => (not_le.mpr j.isLt) ((h e) ▸ bad)
      have := NeZero.pos q
      omega
    exact ⟨by positivity,inv_lt_one_of_one_lt₀ (by exact_mod_cast high)⟩
  exact ⟨le_rfl,zero_lt_one⟩

theorem positive (h : q = 1 → r = c) (j : Fin c) (s : Fin q) :
    0 < read r j s (axis r s j) := by
  rw [entry,if_pos rfl,if_pos rfl]
  exact sub_pos.mpr (avg_bounds h j).2

theorem distinct (h : q = 1 → r = c) (s t : Fin q) (j k : Fin c) (a b : ℝ)
    (ha : 0 < a) (hb : 0 < b) (e : a • axis r s j = b • axis r t k) :
    s=t ∧ j=k ∧ a=b := by
  have l := congrArg (read r j s) e
  rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul] at l
  have pos : 0 < read r j s (axis r t k) := by
    apply pos_of_mul_pos_right _ hb.le
    exact (mul_pos ha (positive h j s)).trans_eq l
  rw [entry] at pos
  by_cases row : j=k
  · subst k
    by_cases col : s=t
    · subst t
      exact ⟨rfl,rfl,mul_right_cancel₀ (positive h j s).ne' l⟩
    rw [if_pos rfl,if_neg col] at pos
    exact (not_lt.mpr (sub_nonpos.mpr (avg_bounds h j).1) pos).elim
  rw [if_neg row] at pos
  exact (lt_irrefl _ pos).elim

def frame (h : q = 1 → r = c) : Frame q c (space q c r) where
  U := turn
  v := axis r
  unit := unit
  add := add
  perm := equivariant
  spread := span
  distinct := distinct h

end Flat
end CutOverlaps.History.Junction.Sharp
end

/-! Reveal all digits except the selected ones. Equality of the two
translations in a quotient determines every selected digit by modular
peeling on one line. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Sharp
open CutOverlaps.History.Tail

variable {q c B : ℕ} [NeZero q] [NeZero c]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Frame
variable (F : Frame q c E) (pB : 0 < B)

abbrev word (x : Path (Hint q c)) (z : Path (Fin (B+1))) : Path (Mark q c B) :=
  visible (zipper (x,z))

def value (x : Path (Hint q c)) (z : Path (Fin (B+1))) (i : ℕ) : E :=
  F.atom (x 0).1 (x i,z i)

omit [NeZero c] in
theorem value_at (j : Fin c) (x : Path (Hint q c)) (z : Path (Fin (B+1))) (i : ℕ)
    (h : x ∈ Sites.selected q j i) : F.value x z i = digit (z i) • F.v 0 j := by
  simp only [value,atom,h.1,h.2,add_zero]

omit [NeZero c] in
theorem reveal {V : Submodule ℝ E} {j : Fin c} (live : F.v 0 j ∉ V)
    (x : Path (Hint q c)) (n : ℕ) (u v : Path (Fin (B+1)))
    (same : ∀ i : Fin n, x ∉ Sites.selected q j i.val → u i.val = v i.val)
    (e : points (F.input pB).f (chunk n (word x u)) 0 -
      points (F.input pB).f (chunk n (word x v)) 0 ∈ V) :
    ∀ i : Fin n, u i.val = v i.val := by
  rw [word,word,F.expansion pB,F.expansion pB] at e
  have eq := Peel.modular pB live (fun i : Fin n => u i.val) (fun i => v i.val)
    (x := fun i => F.value x u i.val) (y := fun i => F.value x v i.val)
  refine congrFun (eq (fun i => ?_) e)
  by_cases h : x ∈ Sites.selected q j i.val
  · rw [F.value_at j x u i.val h,F.value_at j x v i.val h]
    simp only [digit,add_smul,add_sub_add_right_eq_sub]
  simp only [value,same i h,sub_self]

end Frame
end CutOverlaps.History.Junction.Sharp
end

/-! The exceptional report is blank when the state is correct. Its single
letter entropy vanishes for rare errors, uniformly along any sequence of
strictly positive state laws. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Sharp
open CutOverlaps.History.Tail

attribute [local instance] Digit.flat_prob
variable {q c B : ℕ} [NeZero q] [NeZero c]

def blank (q c B : ℕ) [NeZero q] [NeZero c] : Mark q c B := ((0,0,0),0)

def mask (u : Mark q c B) := if u.1.2.1 = 0 then blank q c B else u

def single (q c B : ℕ) [NeZero q] [NeZero c] : Report (Mark q c B) (Mark q c B) :=
  Report.point (measurable_of_countable mask)

def penalty (q c B : ℕ) [NeZero q] [NeZero c] (a b : Weight) :=
  Report.H (site q c B a b) (single q c B) * Real.log 2

theorem masked_mass (q c B : ℕ) [NeZero q] [NeZero c] (a b : Weight) :
    1 - b.val ≤ Report.mass (site q c B a b) (single q c B) (blank q c B) := by
  let f : Mark q c B → Fin q := fun x => x.1.2.1
  have mf : MeasurePreserving f (site q c B a b) (b.pick q) :=
    measurePreserving_fst.comp (measurePreserving_snd.comp measurePreserving_fst)
  have z : 1 - b.val ≤ (b.pick q).real {0} := by
    rw [b.at_zero]
    exact le_add_of_nonneg_right (mul_nonneg b.pos.le (by positivity))
  rw [←preReal mf (measurableSet_singleton _)] at z
  apply z.trans
  refine measureReal_mono ?_
  intro u hu
  exact if_pos (show u.1.2.1 = 0 from hu)

theorem penalty_limit (q c B : ℕ) [NeZero q] [NeZero c] (a : ℕ → Weight) :
    Tendsto (fun n => penalty q c B (a n) (Weight.rare n)) atTop (𝓝 0) := by
  apply Peel.calm (fun n => site q c B (a n) (Weight.rare n))
    (fun _ => single q c B) (fun _ => blank q c B)
  have low := (tendsto_const_nhds (x := (1:ℝ))).sub Weight.rare_limit
  rw [sub_zero] at low
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le low tendsto_const_nhds
    (fun n => masked_mass _ _ _ _ _) ?_
  intro n
  exact measureReal_le_one

end CutOverlaps.History.Junction.Sharp
end

/-! Every real finite-dimensional inner product space of positive dimension
admits one of the cyclic frames. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Sharp
open CutOverlaps.History.Tail

variable {q c B : ℕ} [NeZero q] [NeZero c]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open Module

namespace Frame
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (F : Frame q c E) (e : E ≃ₗᵢ[ℝ] H)

def transfer : Frame q c H where
  U s := (e.symm.trans (F.U s)).trans e
  v s j := e (F.v s j)
  unit := by
    apply LinearIsometryEquiv.ext
    intro x
    change e (F.U 0 (e.symm x)) = x
    rw [F.unit]
    exact e.apply_symm_apply x
  add s t := by
    apply LinearIsometryEquiv.ext
    intro x
    change e (F.U (s+t) (e.symm x)) = e (F.U s (e.symm (e (F.U t (e.symm x)))))
    rw [e.symm_apply_apply,F.add]
    rfl
  perm s t j := by
    change e (F.U s (e.symm (e (F.v t j)))) = _
    rw [e.symm_apply_apply,F.perm]
  spread W h := by
    have g := F.spread (W.comap e.toLinearEquiv.toLinearMap) h
    apply top_unique
    intro x _
    obtain ⟨y,rfl⟩ := e.surjective x
    have a : y ∈ W.comap e.toLinearEquiv.toLinearMap := by rw [g]; exact Submodule.mem_top
    exact a
  distinct s t j k a b pa pb h := by
    rw [←map_smul,←map_smul] at h
    exact F.distinct _ _ _ _ _ _ pa pb (e.injective h)

end Frame

theorem frames (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hd : 0 < finrank ℝ E) {m : ℕ} (hm : 0 < m) :
    ∃ q c : ℕ, ∃ _ : NeZero q, ∃ _ : NeZero c, q ≤ m ∧
      c = ⌈(finrank ℝ E : ℝ)/m⌉₊ ∧ Nonempty (Frame q c E) := by
  obtain ⟨n,k,r,pn,le,pk,ek,hr,small,dim⟩ := rows hd hm
  letI : NeZero n := ⟨pn.ne'⟩
  letI : NeZero k := ⟨pk.ne'⟩
  have e : finrank ℝ (Flat.space n k r) = finrank ℝ E :=
    Nat.add_right_cancel ((Flat.rank hr).trans dim.symm)
  let T := (stdOrthonormalBasis ℝ (Flat.space n k r)).equiv (stdOrthonormalBasis ℝ E) (finCongr e)
  exact ⟨n,k,inferInstance,inferInstance,le,ek,⟨(Flat.frame small).transfer T⟩⟩

end CutOverlaps.History.Junction.Sharp
end

/-! The cost of recording the initial state and all erroneous sites is at
most the state alphabet charge plus n times the one-site penalty. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Sharp
open CutOverlaps.History.Tail

attribute [local instance] Digit.flat_prob
variable {q c B : ℕ} [NeZero q] [NeZero c]

abbrev tape (q c B : ℕ) [NeZero q] [NeZero c] (a b : Weight) :=
  Line.independent (site q c B a b)

def flags (q c B : ℕ) [NeZero q] [NeZero c] (n : ℕ) :
    Report (Path (Mark q c B)) (Fin n → Mark q c B) :=
  Report.point (measurable_pi_iff.mpr fun i =>
    (measurable_of_countable mask).comp (measurable_pi_apply (X := fun _ : ℤ => Mark q c B) i.val))

def first (q c B : ℕ) : Report (Path (Mark q c B)) (Fin q) :=
  Report.point ((measurable_of_countable state).comp
    (measurable_pi_apply (X := fun _ : ℤ => Mark q c B) 0))

abbrev Book (q c B n : ℕ) := Fin q × (Fin n → Mark q c B)

def book (q c B : ℕ) [NeZero q] [NeZero c] (n : ℕ) :
    Report (Path (Mark q c B)) (Book q c B n) := (first q c B).pair (flags q c B n)

variable (q c B : ℕ) [NeZero q] [NeZero c] (a b : Weight)

theorem flags_price (n : ℕ) :
    Report.H (tape q c B a b) (flags q c B n) ≤
      n * Report.H (site q c B a b) (single q c B) := by
  let μ := tape q c B a b
  induction n with
  | zero =>
    have z := (Report.uniform μ (flags q c B 0)).2
    simpa [μ] using z
  | succ n ih =>
    have mp : MeasurePreserving (fun x : Path (Mark q c B) => x n) μ (site q c B a b) :=
      ⟨measurable_pi_apply _,Measure.infinitePi_map_eval _ _⟩
    let last := (single q c B).pull mp.measurable
    have h := Report.combined (Report.uniform μ (flags q c B n)).1 (Report.uniform μ last).1
    have d := (Report.finer (Y := flags q c B (n+1)) h.1 (ae_of_all _ fun x =>
      ae_of_all _ fun y e => by
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · exact congrArg Prod.snd e
        exact congrFun (congrArg Prod.fst e) j)).2
    have l : Report.H μ last = Report.H (site q c B a b) (single q c B) :=
      Report.h_pull mp _
    rw [Nat.cast_succ,add_mul,one_mul]
    exact d.trans (h.2.trans (add_le_add ih l.le))

theorem book_price (n : ℕ) :
    Report.H (tape q c B a b) (book q c B n) * Real.log 2 ≤
      Real.log q + n * penalty q c B a b := by
  let μ := tape q c B a b
  have init := Report.uniform μ (first q c B)
  have h := (Report.combined init.1 (Report.uniform μ (flags q c B n)).1).2
  have g := mul_le_mul_of_nonneg_right
    (h.trans (add_le_add init.2 (flags_price q c B a b n))) log_two_pos.le
  rw [Fintype.card_fin,add_mul,div_mul_cancel₀ _ log_two_pos.ne',mul_assoc] at g
  exact g

end CutOverlaps.History.Junction.Sharp
end

/-! The correctly transported part is coded in c scalar coordinates.
The bounded coefficient vector uses all digits, even at erroneous sites. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Sharp
open CutOverlaps.History.Tail

variable {q c B : ℕ}
namespace Frame

abbrev Vector (c : ℕ) := EuclideanSpace ℝ (Fin c)

def coord (x : Mark q c B) : Vector c :=
  EuclideanSpace.single x.1.2.2 (digit x.2)

theorem norm_coord (x : Mark q c B) : ‖coord x‖ ≤ (B:ℝ)+1 := by
  rw [coord,PiLp.norm_single,Real.norm_of_nonneg (digit_pos _).le]
  exact add_le_add_left (Nat.cast_le.mpr (Nat.le_of_lt_succ x.2.isLt)) _

def coeff (n : ℕ) (x : Path (Mark q c B)) : Vector c :=
  ∑ i : Fin n, ratio B ^ i.val • coord (x i.val)

theorem coeff_m (n : ℕ) : Measurable (coeff (q := q) (c := c) (B := B) n) := by
  unfold coeff
  exact Finset.measurable_sum _ fun i _ =>
    measurable_const.smul ((measurable_of_countable coord).comp
      (measurable_pi_apply (X := fun _ : ℤ => Mark q c B) (i.val:ℤ)))

def radius (B : ℕ) : ℝ := (1-ratio B)⁻¹ * (B+1)

theorem radius_pos (B : ℕ) : 0 ≤ radius B :=
  mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr (ratio_small B).le)) (by positivity)

theorem bound (pB : 0 < B) (n : ℕ) (x : Path (Mark q c B)) :
    ‖coeff n x‖ ≤ radius B := by
  have e := hasSum_geometric_of_lt_one (ratio_pos pB).le (ratio_small B)
  have s : (∑ i : Fin n, ratio B ^ i.val) ≤ (1-ratio B)⁻¹ := by
    rw [Fin.sum_univ_eq_sum_range (fun j => ratio B ^ j)]
    exact (e.summable.sum_le_tsum _ (fun i _ => pow_nonneg (ratio_pos pB).le i)).trans_eq e.tsum_eq
  calc
    _ ≤ ∑ i : Fin n, ‖ratio B ^ i.val • coord (x i.val)‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin n, ratio B ^ i.val * ((B:ℝ)+1) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have r := pow_nonneg (ratio_pos pB).le i.val
      rw [norm_smul,Real.norm_of_nonneg r]
      exact mul_le_mul_of_nonneg_left (norm_coord _) r
    _ ≤ _ := by
      rw [←Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right s (by positivity)

end Frame
end CutOverlaps.History.Junction.Sharp
end

/-! A linear synthesis map on one frame plus a correction for the
recorded errors reconstructs the translation of a product exactly. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Sharp
open CutOverlaps.History.Tail

variable {q c B : ℕ} [NeZero q] [NeZero c]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Frame
variable (F : Frame q c E)

def linear (s : Fin q) : Vector c →ₗ[ℝ] E where
  toFun x := ∑ j : Fin c, x j • F.v s j
  map_add' x y := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' a x := by simp [Finset.smul_sum,smul_smul]

def build (s : Fin q) : Vector c →L[ℝ] E := (F.linear s).toContinuousLinearMap

omit [NeZero c] in
theorem build_coord (s : Fin q) (x : Mark q c B) :
    F.build s (coord x) = digit x.2 • F.v s x.1.2.2 := by
  change (∑ j : Fin c, coord x j • F.v s j) = _
  rw [Finset.sum_eq_single x.1.2.2]
  · simp [coord]
  · intro j _ ne
    simp [coord,ne]
  simp

def repair (s : Fin q) (x : Mark q c B) : E :=
  F.atom s x - digit x.2 • F.v s x.1.2.2

theorem repaired (s : Fin q) (x : Mark q c B) :
    F.build s (coord x) + F.repair s (mask x) = F.atom s x := by
  rw [F.build_coord,mask]
  by_cases h : x.1.2.1 = 0
  · simp [h,repair,atom,blank]
  rw [if_neg h,repair]
  abel

def rebuild {n : ℕ} (y : Book q c B n) (z : Vector c) : E :=
  F.build y.1 z + ∑ i : Fin n, ratio B ^ i.val • F.repair y.1 (y.2 i)

theorem exact_rebuild (pB : 0 < B) (x : Path (Mark q c B)) (n : ℕ) :
    F.rebuild (book q c B n x) (coeff n x) =
      points (F.input pB).f (chunk n (visible x)) 0 := by
  rw [F.expansion pB x n,rebuild,coeff,map_sum,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,←smul_add]
  exact congrArg (fun v => ratio B ^ i.val • v) (F.repaired (state (x 0)) (x i.val))

def size : ℝ := ∑ s : Fin q, ‖F.build s‖

omit [NeZero c] in
theorem size_nn : 0 ≤ F.size := Finset.sum_nonneg fun _ _ => norm_nonneg _

omit [NeZero c] in
theorem size_le (s : Fin q) : ‖F.build s‖ ≤ F.size :=
  Finset.single_le_sum (f := fun t => ‖F.build t‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ s)

omit [NeZero c] in
theorem distance {n : ℕ} (y : Book q c B n) (x z : Vector c) :
    dist (F.rebuild y x) (F.rebuild y z) ≤ F.size * dist x z := by
  rw [rebuild,rebuild,dist_add_right,dist_eq_norm,dist_eq_norm,←map_sub]
  exact ((F.build y.1).le_opNorm _).trans (mul_le_mul_of_nonneg_right
    (F.size_le y.1) (norm_nonneg _))

end Frame
end CutOverlaps.History.Junction.Sharp
end

/-! The mesh of the c coordinates pays c times the scale, regardless of
the ambient dimension and of the current state probabilities. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Sharp
open CutOverlaps.History.Tail

variable {q c B : ℕ} [NeZero q] [NeZero c]
namespace Frame

abbrev Summary (q c B n : ℕ) := Book q c B n × Mesh.Index (Vector c)

def pack (q c B n : ℕ) [NeZero q] [NeZero c] (t : ℝ) :
    Report (Path (Mark q c B)) (Summary q c B n) :=
  (book q c B n).pair (Mesh.read (coeff_m n) t)

theorem coeff_price (pB : 0 < B) (a b : Weight) (n : ℕ) {t : ℝ} (pt : 0 ≤ t) :
    Report.FiniteCost (tape q c B a b) (Mesh.read (coeff_m n) t) ∧
    Report.H (tape q c B a b) (Mesh.read (coeff_m n) t) * Real.log 2 ≤
      Mesh.overhead (Vector c) (radius B) + c*t := by
  let μ := tape q c B a b
  let ν := μ.map (coeff n)
  have mp : MeasurePreserving (coeff n) μ ν := ⟨coeff_m n,rfl⟩
  haveI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map mp.measurable.aemeasurable
  have ae : ∀ᵐ y ∂ν, ‖y‖ ≤ radius B :=
    (ae_map_iff mp.measurable.aemeasurable (measurableSet_le measurable_norm
      measurable_const)).mpr (ae_of_all _ fun x => bound pB n x)
  obtain ⟨paid,h⟩ := Mesh.grid_bound (radius_pos B) ae t
  refine ⟨Report.cost_pull mp paid,?_⟩
  rw [Mesh.H,←Report.h_pull mp,finrank_euclideanSpace_fin,max_eq_left pt] at h
  exact h

theorem pack_price (pB : 0 < B) (a b : Weight) (n : ℕ) {t : ℝ} (pt : 0 ≤ t) :
    Report.FiniteCost (tape q c B a b) (pack q c B n t) ∧
    Report.H (tape q c B a b) (pack q c B n t) * Real.log 2 ≤
      Real.log q + n * penalty q c B a b + (Mesh.overhead (Vector c) (radius B) + c*t) := by
  have cost := coeff_price (q := q) (c := c) pB a b n pt
  have both := Report.combined (Report.uniform (tape q c B a b) (book q c B n)).1 cost.1
  refine ⟨both.1,(mul_le_mul_of_nonneg_right both.2 log_two_pos.le).trans ?_⟩
  rw [add_mul]
  exact add_le_add (book_price q c B a b n) cost.2

end Frame
end CutOverlaps.History.Junction.Sharp
end
