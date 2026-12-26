import Mathlib.Analysis.PSeries
import Mathlib.Data.Fintype.Vector
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Sum a nonnegative block mass by the number of symbols after its marker. -/

noncomputable section
open Set Filter Topology Function
open scoped Classical ENNReal
namespace CutOverlaps.Renewal

namespace Weights

variable {A : Type*} [Fintype A] {w : List A → ℝ} {p : ℕ → ℝ} {m : ℝ}

theorem count (A : Type*) [Fintype A] (n : ℕ) :
    Fintype.card (List.Vector A n) = Fintype.card A ^ n := by
  rw [Fintype.card_congr (Equiv.vectorEquivFin A n),Fintype.card_fun,Fintype.card_fin]

theorem by_length (nn : ∀ t, 0 ≤ w t)
    (level : ∀ n, ∑ v : List.Vector A n, w v.toList = p n) (h : HasSum p m) :
    HasSum w m := by
  let e : (Σ n, List.Vector A n) ≃ List A := Equiv.sigmaFiberEquiv List.length
  have rows (n : ℕ) : HasSum (fun v : List.Vector A n => (w ∘ e) ⟨n,v⟩) (p n) := by
    rw [←level n]
    exact hasSum_fintype (fun v : List.Vector A n => w v.toList)
  have sum : Summable (w ∘ e) :=
    (summable_sigma_of_nonneg (f:=w ∘ e) (fun _ => nn _)).mpr
      ⟨fun n => (rows n).summable,h.summable.congr (fun n => (rows n).tsum_eq.symm)⟩
  apply e.hasSum_iff.mp
  exact sum.hasSum_iff.mpr ((sum.hasSum.sigma rows).unique h)

theorem weighted_size (nn : ∀ t, 0 ≤ w t)
    (level : ∀ n, ∑ v : List.Vector A n, w v.toList = p n)
    (h : HasSum (fun n : ℕ => ((n:ℝ)+1)*p n) m) :
    HasSum (fun t => ((t.length:ℝ)+1)*w t) m := by
  refine by_length (fun t => mul_nonneg (by positivity) (nn _)) ?_ h
  intro n
  simp only [List.Vector.toList_length,←Finset.mul_sum,level]

end Weights

end CutOverlaps.Renewal
end

/-! Normalization and finite mean of the power laws on lengths starting at zero. -/

noncomputable section
open Set Filter Topology Function
open scoped Classical ENNReal
namespace CutOverlaps.Renewal

namespace Weights

def term (a : ℝ) (n : ℕ) := ((n:ℝ)+1)^(-a)

def constant (a : ℝ) := (∑' n : ℕ, term a n)⁻¹

theorem positive (a : ℝ) (n : ℕ) : 0 < term a n :=
  Real.rpow_pos_of_pos (by positivity) _

theorem sum {a : ℝ} (h : 1 < a) : Summable (term a) := by
  have s := Real.summable_nat_rpow.mpr (neg_lt_neg h)
  simpa [term] using (summable_nat_add_iff 1).mpr s

theorem norm_pos {a : ℝ} (h : 1 < a) : 0 < constant a :=
  inv_pos.mpr ((sum h).tsum_pos (fun n => (positive a n).le) 0 (positive a 0))

theorem normalized {a : ℝ} (h : 1 < a) :
    HasSum (fun n => constant a * term a n) 1 := by
  have pos := (sum h).tsum_pos (fun n => (positive a n).le) 0 (positive a 0)
  simpa only [constant,inv_mul_cancel₀ pos.ne'] using (sum h).hasSum.mul_left (constant a)

theorem weighted (a : ℝ) (n : ℕ) :
    ((n:ℝ)+1) * (constant a * term a n) = constant a * term (a-1) n := by
  unfold term
  rw [show -(a-1)=1+(-a) by ring,Real.rpow_add (by positivity),Real.rpow_one]
  ring

theorem mean {a : ℝ} (h : 2 < a) :
    Summable (fun n : ℕ => ((n:ℝ)+1)*(constant a * term a n)) := by
  simp only [weighted]
  exact (sum (a:=a-1) (by linarith)).mul_left _

end Weights

end CutOverlaps.Renewal
end

/-! The binary renewal example: ordinary gaps with inverse-cube probability. -/

noncomputable section
open Set Filter Topology Function
open scoped Classical ENNReal
namespace CutOverlaps.Renewal

namespace Cubic

/-- Length n here means that successive markers are n+1 sites apart. -/
def C := Weights.constant 3
def p (n : ℕ) := C / ((n:ℝ)+1)^3
def m := ∑' n : ℕ, ((n:ℝ)+1)*p n
def w (t : List Unit) := p t.length
def tail (n : ℕ) := ∑' i : ℕ, p (n+i)

theorem C_pos : 0 < C := Weights.norm_pos (by norm_num)
theorem p_pos (n : ℕ) : 0 < p n := div_pos C_pos (by positivity)
theorem w_pos (t : List Unit) : 0 < w t := p_pos _

theorem p_eq (n : ℕ) : p n = Weights.constant 3 * Weights.term 3 n := by
  unfold p Weights.term C
  rw [Real.rpow_neg (by positivity),div_eq_mul_inv]
  norm_num

theorem p_sum : HasSum p 1 :=
  (Weights.normalized (a:=3) (by norm_num)).congr_fun p_eq

theorem p_mean : HasSum (fun n : ℕ => ((n:ℝ)+1)*p n) m := by
  unfold m
  exact ((Weights.mean (a:=3) (by norm_num)).congr
    (fun n => congrArg (((n:ℝ)+1) * ·) (p_eq n).symm)).hasSum

theorem m_pos : 0 < m :=
  p_mean.summable.tsum_pos (fun i => mul_nonneg (by positivity) (p_pos i).le)
    0 (mul_pos (by positivity) (p_pos 0))

theorem level (n : ℕ) : ∑ v : List.Vector Unit n, w v.toList = p n := by
  simp [w]

theorem total : HasSum w 1 := Weights.by_length (fun t => (w_pos t).le) level p_sum

theorem size : HasSum (fun t => ((t.length:ℝ)+1)*w t) m :=
  Weights.weighted_size (fun t => (w_pos t).le) level p_mean

theorem tail_sum (n : ℕ) : HasSum (fun i : ℕ => p (n+i)) (tail n) := by
  have h : Summable (fun i => p (n+i)) :=
    p_sum.summable.comp_injective (i:=fun i => n+i) (fun _ _ he => Nat.add_left_cancel he)
  exact h.hasSum

theorem tail_zero : tail 0 = 1 := by
  simpa [tail] using p_sum.tsum_eq

theorem tail_pos (n : ℕ) : 0 < tail n :=
  (tail_sum n).summable.tsum_pos (fun i => (p_pos (n+i)).le) 0 (p_pos n)

end Cubic

end CutOverlaps.Renewal
end

/-! The length law for the copying example. -/

noncomputable section
open Set Filter Topology Function
open scoped Classical ENNReal
namespace CutOverlaps.Renewal

namespace Copy

def C := Weights.constant (5/2)
def p (j : ℕ) := C * Weights.term (5/2) j
def m := ∑' j : ℕ, ((j:ℝ)+1)*p j

theorem C_pos : 0 < C := Weights.norm_pos (by norm_num)

theorem p_eq (j : ℕ) : p j = C*((j:ℝ)+1)^(-(5/2):ℝ) := rfl

theorem p_pos (j : ℕ) : 0 < p j := mul_pos C_pos (Weights.positive _ _)

theorem p_sum : HasSum p 1 := Weights.normalized (a:=5/2) (by norm_num)

theorem p_mean : HasSum (fun j : ℕ => ((j:ℝ)+1)*p j) m :=
  (Weights.mean (a:=5/2) (by norm_num)).hasSum

theorem m_pos : 0 < m :=
  p_mean.summable.tsum_pos (fun i => mul_nonneg (by positivity) (p_pos i).le)
    0 (mul_pos (by positivity) (p_pos 0))

theorem weighted (j : ℕ) :
    ((j:ℝ)+1)*p j = C * ((j:ℝ)+1)^(-(3/2):ℝ) := by
  have h := Weights.weighted (5/2) j
  rw [show (5/2:ℝ)-1=3/2 by norm_num] at h
  exact h

end Copy

end CutOverlaps.Renewal
end

/-! Two-sided inverse-square tail bounds by telescoping the reciprocal square. -/

noncomputable section
open Set Filter Topology Function
open scoped Classical ENNReal
namespace CutOverlaps.Renewal

namespace Cubic

def square (n : ℕ) := C/((n:ℝ)+1)^2

theorem square_eq (n : ℕ) : square n = ((n:ℝ)+1)*p n := by
  unfold square p
  field_simp

theorem telescope (n : ℕ) :
    HasSum (fun i : ℕ => square (n+i) - square (n+i+1)) (square n) := by
  have all : Summable square := p_mean.summable.congr (fun m => (square_eq m).symm)
  have hs : Summable (fun i => square (n+i)) :=
    all.comp_injective (i:=fun i => n+i) (fun _ _ he => Nat.add_left_cancel he)
  have ht := (summable_nat_add_iff 1).mpr hs
  have h := hs.hasSum.sub ht.hasSum
  rw [hs.tsum_eq_zero_add,add_sub_cancel_right,Nat.add_zero] at h
  simpa only [Nat.add_assoc] using h

theorem one_step (i : ℕ) :
    1/2*(square i - square (i+1)) ≤ p i ∧ p i ≤ 2*(square i - square (i+1)) := by
  have pos := C_pos
  unfold p square
  rw [Nat.cast_add,Nat.cast_one]
  set x := (i:ℝ)+1
  have hx : 1 ≤ x := by unfold x; simp
  have xp : 0 < x := zero_lt_one.trans_le hx
  constructor
  · field_simp
    nlinarith
  · field_simp
    nlinarith

theorem tail_bounds (n : ℕ) :
    1/2*(C/((n:ℝ)+1)^2) ≤ tail n ∧ tail n ≤ 2*(C/((n:ℝ)+1)^2) := by
  constructor
  · exact hasSum_le (fun i => (one_step (n+i)).1) ((telescope n).mul_left _) (tail_sum n)
  · exact hasSum_le (fun i => (one_step (n+i)).2) (tail_sum n) ((telescope n).mul_left _)

end Cubic

end CutOverlaps.Renewal
end

/-! The copied half-length has a divergent second moment on the even subsequence. -/

noncomputable section
open Set Filter Topology Function
open scoped Classical ENNReal
namespace CutOverlaps.Renewal

namespace Copy

theorem harmonic (j : ℕ) :
    (1:ℝ)/j ≤ 27/C * ((j:ℝ)^2*p (2*j)) := by
  rcases j.eq_zero_or_pos with rfl|pj
  · norm_num
  have lo : (1:ℝ) ≤ (j:ℝ) := by exact_mod_cast pj
  have hi : 2*(j:ℝ)+1 ≤ 3*(j:ℝ) := by linarith
  have pc := C_pos
  have pe : 1 ≤ 2*(j:ℝ)+1 := by linarith
  have bound : (2*(j:ℝ)+1)^((5:ℝ)/2) ≤ (3*(j:ℝ))^3 := by
    have h := Real.rpow_le_rpow_of_exponent_le pe
      (show (5:ℝ)/2 ≤ ((3:ℕ):ℝ) by norm_num)
    rw [Real.rpow_natCast] at h
    exact h.trans (pow_le_pow_left₀ (by positivity) hi _)
  rw [p_eq,Nat.cast_mul,Nat.cast_ofNat,Real.rpow_neg (by positivity)]
  calc
    _ = 27/C * ((j:ℝ)^2 * (C * ((3*(j:ℝ))^3)⁻¹)) := by field_simp; ring
    _ ≤ _ := by
      gcongr

theorem quadratic :
    Tendsto (fun n => ∑ j ∈ Finset.range n, (j:ℝ)^2*p (2*j)) atTop atTop := by
  refine (not_summable_iff_tendsto_nat_atTop_of_nonneg
    (f:=fun j : ℕ => (j:ℝ)^2*p (2*j))
    (fun j => mul_nonneg (sq_nonneg _) (p_pos _).le)).mp ?_
  intro h
  exact Real.not_summable_one_div_natCast
    ((h.mul_left (27/C)).of_nonneg_of_le (fun _ => by positivity) harmonic)

end Copy

end CutOverlaps.Renewal
end

/-! Uniform constants on the entire diagonal window, including both cut-index conventions. -/

noncomputable section
open Set Filter Topology Function
open scoped Classical ENNReal
namespace CutOverlaps.Renewal

namespace Cubic

theorem window {n i : ℕ} (lo : n ≤ i) (hi : i ≤ 2*n+1) (d : ℕ) :
    C/(2*((n:ℝ)+1))^d ≤ C/((i:ℝ)+1)^d ∧ C/((i:ℝ)+1)^d ≤ C/((n:ℝ)+1)^d := by
  have l : (n:ℝ) ≤ i := by exact_mod_cast lo
  have h : (i:ℝ) ≤ 2*n+1 := by exact_mod_cast hi
  constructor
  · apply div_le_div_of_nonneg_left C_pos.le (by positivity)
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  · exact div_le_div_of_nonneg_left C_pos.le (by positivity)
      (pow_le_pow_left₀ (by positivity) (by linarith) _)

theorem comparison {n i j : ℕ} (lo : n ≤ i) (hi : i ≤ 2*n+1)
    (jl : n ≤ j) (jh : j ≤ 2*n+1) :
    C/(16*m)/((n:ℝ)+1) ≤ tail n * tail i / (m*p j) ∧
    tail n * tail i / (m*p j) ≤ (32*C/m)/((n:ℝ)+1) := by
  have positive := C_pos
  have mp := m_pos
  have ilo := (mul_le_mul_of_nonneg_left (window lo hi 2).1
    (show (0:ℝ) ≤ 1/2 by norm_num)).trans (tail_bounds i).1
  have ihi := (tail_bounds i).2.trans
    (mul_le_mul_of_nonneg_left (window lo hi 2).2 (by norm_num))
  have jlo := mul_le_mul_of_nonneg_left (window jl jh 3).1 mp.le
  have jhi := mul_le_mul_of_nonneg_left (window jl jh 3).2 mp.le
  constructor

  · calc
      _ = (1/2*(C/((n:ℝ)+1)^2)) * (1/2*(C/(2*((n:ℝ)+1))^2)) /
          (m*(C/((n:ℝ)+1)^3)) := by field_simp; norm_num
      _ ≤ tail n * tail i / (m*(C/((n:ℝ)+1)^3)) :=
        div_le_div_of_nonneg_right
          (mul_le_mul (tail_bounds n).1 ilo (by positivity) (tail_pos n).le) (by positivity)
      _ ≤ _ := div_le_div_of_nonneg_left (mul_pos (tail_pos _) (tail_pos _)).le
        (mul_pos mp (p_pos j)) jhi
  · calc
      _ ≤ tail n * tail i / (m*(C/(2*((n:ℝ)+1))^3)) :=
        div_le_div_of_nonneg_left (mul_pos (tail_pos _) (tail_pos _)).le (by positivity) jlo
      _ ≤ (2*(C/((n:ℝ)+1)^2)) * (2*(C/((n:ℝ)+1)^2)) / (m*(C/(2*((n:ℝ)+1))^3)) :=
        div_le_div_of_nonneg_right
          (mul_le_mul (tail_bounds n).2 ihi (tail_pos i).le (by positivity)) (by positivity)
      _ = _ := by field_simp; norm_num

end Cubic

end CutOverlaps.Renewal
end

/-! A fair half-block repeated twice. The mass is defined by pushing forward the finite uniform law. -/

noncomputable section
open Set Filter Topology Function
open scoped Classical ENNReal
namespace CutOverlaps.Renewal

namespace Copy

def flat (n : ℕ) := (1:ℝ)/(2:ℝ)^n
def doubled (j : ℕ) (t : List Bool) :=
  ∑ v : List.Vector Bool j, if t = v.toList ++ v.toList then flat j else 0

theorem flat_pos (n : ℕ) : 0 < flat n := by unfold flat; positivity

theorem flat_sum (n : ℕ) : (∑ _ : List.Vector Bool n, flat n) = 1 := by
  rw [Finset.sum_const,Finset.card_univ,Weights.count,Fintype.card_bool,nsmul_eq_mul,flat]
  push_cast
  field_simp

theorem double_nn (j : ℕ) (t : List Bool) : 0 ≤ doubled j t := by
  refine Finset.sum_nonneg fun _ _ => ?_
  split
  · exact (flat_pos j).le
  · exact le_rfl

theorem double_sum {n j : ℕ} (eq : n = 2*j) :
    ∑ v : List.Vector Bool n, doubled j v.toList = 1 := by
  unfold doubled
  rw [Finset.sum_comm,←flat_sum j]
  apply Finset.sum_congr rfl
  intro w _
  let u : List.Vector Bool n := ⟨w.toList ++ w.toList,by
    rw [List.length_append,List.Vector.toList_length,eq,two_mul]⟩
  have same (v : List.Vector Bool n) : v.toList = w.toList ++ w.toList ↔ v = u :=
    show v.toList = u.toList ↔ v = u from List.Vector.toList_injective.eq_iff
  simp only [same]
  exact Fintype.sum_ite_eq' u (fun _ => flat j)

theorem double_hit {j : ℕ} (t : List Bool) (ht : t.length = j) :
    flat j ≤ doubled j (t++t) := by
  let v : List.Vector Bool j := ⟨t,ht⟩
  have bound := Finset.single_le_sum
    (s:=Finset.univ)
    (f:=fun u : List.Vector Bool j => if t++t = u.toList ++ u.toList then flat j else 0)
    (fun _ _ => ite_nonneg (flat_pos j).le le_rfl) (Finset.mem_univ v)
  simpa only [show v.toList = t from rfl, if_true] using bound

end Copy

end CutOverlaps.Renewal
end

/-! Bounds on the ratio of the independent to the actual cylinder weights. -/

noncomputable section
open Set Filter Topology Function
open scoped Classical ENNReal
namespace CutOverlaps.Renewal

namespace Cubic

/-- Markers at −(n+1) and n, with n bits of the gap on each side. -/
theorem balanced (n : ℕ) :
    C/(16*m)/((n:ℝ)+1) ≤ tail n * tail n / (m*p (2*n)) ∧
    tail n * tail n / (m*p (2*n)) ≤ (32*C/m)/((n:ℝ)+1) :=
  comparison le_rfl (by omega) (by omega) (by omega)

/-- Markers at −(n+1) and n+1, the actual diagonal in the renewal example. -/
theorem diagonal (n : ℕ) :
    C/(16*m)/((n:ℝ)+1) ≤ tail n * tail (n+1) / (m*p (2*n+1)) ∧
    tail n * tail (n+1) / (m*p (2*n+1)) ≤ (32*C/m)/((n:ℝ)+1) :=
  comparison (by omega) (by omega) (by omega) le_rfl

/-- Markers at −1 and n. -/
theorem boundary (n : ℕ) :
    1/(2*m)*((n:ℝ)+1) ≤ tail 0 * tail n / (m*p n) ∧
    tail 0 * tail n / (m*p n) ≤ (2/m)*((n:ℝ)+1) := by
  rw [tail_zero,one_mul]
  have pos := C_pos
  have mp := m_pos
  constructor
  · calc
      _ = (1/2*(C/((n:ℝ)+1)^2)) / (m*p n) := by rw [p]; field_simp
      _ ≤ _ := div_le_div_of_nonneg_right (tail_bounds n).1 (mul_pos mp (p_pos n)).le
  · calc
      _ ≤ (2*(C/((n:ℝ)+1)^2)) / (m*p n) :=
        div_le_div_of_nonneg_right (tail_bounds n).2 (mul_pos mp (p_pos n)).le
      _ = _ := by rw [p]; field_simp

end Cubic

end CutOverlaps.Renewal
end

/-! The ordinary block law. The independent fair marker is recorded separately. -/

noncomputable section
open Set Filter Topology Function
open scoped Classical ENNReal
namespace CutOverlaps.Renewal

namespace Copy

/-- Odd lengths and the empty block always use independent fair bits.
At each positive even length, half the law is a doubled fair string. -/
def kernel (n : ℕ) (t : List Bool) :=
  if 0 < n ∧ n % 2 = 0 then (flat n + doubled (n/2) t)/2 else flat n

def w (t : List Bool) := p t.length * kernel t.length t

theorem kernel_pos (n : ℕ) (t : List Bool) : 0 < kernel n t := by
  unfold kernel
  split
  · exact half_pos (add_pos_of_pos_of_nonneg (flat_pos n) (double_nn _ _))
  · exact flat_pos n

theorem w_pos (t : List Bool) : 0 < w t := mul_pos (p_pos _) (kernel_pos _ _)

theorem kernel_sum (n : ℕ) :
    ∑ v : List.Vector Bool n, kernel n v.toList = 1 := by
  by_cases h : 0 < n ∧ n % 2 = 0
  · have d : n = 2*(n/2) := by omega
    simp only [kernel,if_pos h,div_eq_mul_inv,←Finset.sum_mul,Finset.sum_add_distrib,flat_sum,double_sum d]
    norm_num
  simpa only [kernel,if_neg h] using flat_sum n

theorem level (n : ℕ) : ∑ v : List.Vector Bool n, w v.toList = p n := by
  simp only [w,List.Vector.toList_length,←Finset.mul_sum,kernel_sum,mul_one]

theorem total : HasSum w 1 := Weights.by_length (fun t => (w_pos t).le) level p_sum

theorem size : HasSum (fun t => ((t.length:ℝ)+1)*w t) m :=
  Weights.weighted_size (fun t => (w_pos t).le) level p_mean

theorem empty : w [] = p 0 := by simp [w,kernel,flat]

theorem singleton (b : Bool) : w [b] = p 1/2 := by
  norm_num [w,kernel,flat]
  ring

theorem even {j : ℕ} (hj : 0 < j) (t : List Bool) (ht : t.length = 2*j) :
    w t = p (2*j) * ((flat (2*j)+doubled j t)/2) := by
  have ok : 0 < 2*j ∧ 2*j % 2 = 0 := by omega
  rw [w,ht,kernel,if_pos ok,show 2*j/2=j by omega]

theorem repeated {j : ℕ} (hj : 0 < j) (t : List Bool) (ht : t.length = j) :
    p (2*j)/2/(2:ℝ)^j ≤ w (t++t) := by
  rw [even hj _ (by rw [List.length_append,ht,two_mul])]
  have bound : flat j ≤ flat (2*j) + doubled j (t++t) :=
    (double_hit t ht).trans (le_add_of_nonneg_left (flat_pos _).le)
  calc
    _ = p (2*j) * (flat j/2) := by unfold flat; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right bound (by norm_num))
      (p_pos _).le

end Copy

end CutOverlaps.Renewal
end
