import MobiusOverlaps.Scales
import MobiusOverlaps.Entropy
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Subadditive

/-! Submultiplicativity and partition sums. Each intrinsic product
is represented once by the diagonal spelling. The full sum has an
exact additional factor 2^n. -/

noncomputable section
open Set Real Function Filter Topology
namespace MobiusOverlaps.Example

theorem run_append (u v : List Letter) (x : Point) :
    run (u ++ v) x = run u (run v x) := by
  induction u with
  | nil => rfl
  | cons a u ih => exact congrArg (step a) ih

theorem scale_append (u v : List Letter) (x : Point) :
    scale (u ++ v) x = scale u (run v x) * scale v x := by
  induction u with
  | nil => simp [scale]
  | cons a u ih => rw [List.cons_append,scale,run_append,ih,scale,mul_assoc]

theorem weight_pos (w : List Letter) : 0 < weight w :=
  lt_of_lt_of_le (by positivity) (weight_bounds w).1

theorem scale_le_weight (w : List Letter) {x : Point} (hx : x ∈ attractor) :
    scale w x ≤ weight w := by
  apply le_csSup _ (mem_image_of_mem _ hx)
  refine ⟨(1/9 : ℝ)^w.length,?_⟩
  rintro _ ⟨y,hy,rfl⟩
  exact (scale_bounds w (in_unit hy)).2

theorem weight_append (u v : List Letter) : weight (u ++ v) ≤ weight u * weight v := by
  apply csSup_le ⟨_,mem_image_of_mem _ contains_zero⟩
  rintro _ ⟨x,hx,rfl⟩
  rw [scale_append]
  have h : run v x ∈ attractor := (run_attractor v hx).symm ▸ eval_attractor _ hx
  exact mul_le_mul (scale_le_weight u h) (scale_le_weight v hx)
    (scale_pos v (in_unit hx)).le (weight_pos u).le

def concatenate (m n : ℕ) : Bits m × Bits n ≃ Bits (m+n) where
  toFun w := Fin.append w.1 w.2
  invFun z := (fun i => z (Fin.castAdd n i), fun i => z (Fin.natAdd m i))
  left_inv w := by ext <;> simp
  right_inv _ := Fin.append_castAdd_natAdd

def representative {n : ℕ} (u : Bits n) := encode (u,u)

theorem representative_append {m n : ℕ} (u : Bits m) (v : Bits n) :
    representative (concatenate m n (u,v)) = representative u ++ representative v := by
  apply word_ext <;>
    simp only [representative,digits_of,normals_of,List.map_append,concatenate,
      Equiv.coe_fn_mk,List.ofFn_fin_append]

def partition (n : ℕ) (s : ℝ) := ∑ u : Bits n, (weight (representative u)) ^ s

def fullPartition (n : ℕ) (s : ℝ) := ∑ w : Spelling n, (weight (encode w)) ^ s

theorem weight_first {n : ℕ} (w : Spelling n) :
    weight (encode w) = weight (representative w.1) :=
  same_weight _ _ ((restricted_iff w (w.1,w.1)).mpr rfl)

theorem full_partition (n : ℕ) (s : ℝ) :
    fullPartition n s = (2 : ℝ)^n * partition n s := by
  rw [fullPartition,Fintype.sum_prod_type,partition,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  simp only [weight_first,Finset.sum_const,Finset.card_univ,bits_card,
    nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]

theorem partition_pos (n : ℕ) (s : ℝ) : 0 < partition n s :=
  Finset.sum_pos (fun _ _ => Real.rpow_pos_of_pos (weight_pos _) _) Finset.univ_nonempty

theorem partition_submultiplicative (m n : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    partition (m+n) s ≤ partition m s * partition n s := by
  rw [partition,← (concatenate m n).sum_comp,Fintype.sum_prod_type,partition,partition,
    Finset.sum_mul]
  apply Finset.sum_le_sum
  intro u _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro v _
  rw [representative_append,←Real.mul_rpow (weight_pos _).le (weight_pos _).le]
  exact Real.rpow_le_rpow (weight_pos _).le (weight_append _ _) hs

theorem pressure_subadditive {s : ℝ} (hs : 0 ≤ s) :
    Subadditive (fun n => log (partition n s)) := by
  intro m n
  have h := Real.log_le_log (partition_pos _ _) (partition_submultiplicative m n hs)
  rwa [Real.log_mul (partition_pos _ _).ne' (partition_pos _ _).ne'] at h

end MobiusOverlaps.Example
