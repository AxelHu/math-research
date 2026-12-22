import EntropySecondOrder.RemoveInput
import EntropySecondOrder.Sparse
import EntropyIncrements.Coordinate

/-!
# One countable coordinate and n ternary coordinates

The entropy of every deletion is an ordinary subsetEntropy of this
one product. The index none denotes the lattice Gaussian.
-/

noncomputable section

open MeasureTheory Real Finset Filter
open scoped Topology

namespace EntropySecondOrder.Example
open EntropyIncrements EntropyIncrements.Gauss

namespace Sparse

variable {n : ℕ} (q : Set.Ioo (0:ℝ) 1)

abbrev Index (n : ℕ) := Option (Fin n)

def Alphabet : Index n → Type
  | none => ℤ
  | some _ => Fin 3

def masses (s : ℝ) : (i : Index n) → Alphabet i → ℝ
  | none => lattice s
  | some _ => freq q

def inputs : (i : Index n) → Alphabet i → ℤ
  | none => id
  | some _ => digit

def output (s : ℝ) (A : Finset (Index n)) := subsetEntropy (masses q s) inputs A

variable {s : ℝ}

theorem masses_pos (hs : 0 < s) (i : Index n) (a : Alphabet i) :
    0 < masses q s i a := by
  cases i
  · exact lattice_pos hs _
  · exact freq_pos q _

theorem masses_total (hs : 0 < s) (i : Index n) : HasSum (masses q s i) 1 := by
  cases i
  · exact lattice_total hs
  · exact (freq_total q) ▸ hasSum_fintype (freq q)

theorem masses_finite (hs : 0 < s) (i : Index n) :
    Summable (fun a => masses q s i a * (-log (masses q s i a))) := by
  cases i
  · exact lattice_finite hs
  · exact (hasSum_fintype (fun a => freq q a * (-log (freq q a)))).summable

def unpack (n : ℕ) : ((i : Index n) → Alphabet i) ≃ Labels n × ℤ where
  toFun a := (fun j => a (some j),a none)
  invFun z i := match i with
    | none => z.2
    | some j => z.1 j
  left_inv a := by funext i; cases i <;> rfl
  right_inv _ := rfl

theorem unpack_weight (s : ℝ) (a : (i : Index n) → Alphabet i) :
    Gauss.weight (masses q s) a = (law q n).joint s (unpack n a) := by
  rw [Gauss.weight,Fintype.prod_option,mul_comm]
  rfl

theorem unpack_total (a : (i : Index n) → Alphabet i) :
    (∑ i, inputs i (a i)) = Noise.shifted (subTotal univ) (unpack n a) := by
  rw [Fintype.sum_option]
  rfl

theorem full (n : ℕ) (s : ℝ) : output q s (univ : Finset (Index n)) =
    (law q n).ent s (subTotal univ) :=
  reindex (unpack n) (unpack_weight q s) unpack_total

theorem erase_none (n : ℕ) (hs : 0 < s) :
    output q s ((univ : Finset (Index n)).erase none) =
      countableEntropy (law q n).p (subTotal univ) := by
  rw [← (law q n).drop hs (subTotal univ)]
  refine reindex (unpack n) (unpack_weight q s) (fun a => ?_)
  rw [sum_erase_eq_sub (mem_univ _),unpack_total]
  change (unpack n a).2 + subTotal univ (unpack n a).1 - (unpack n a).2 = _
  exact add_sub_cancel_left _ _

theorem erase_some (i : Fin n) (s : ℝ) :
    output q s (univ.erase (some i)) =
      (law q n).ent s (subTotal (univ.erase i)) := by
  refine reindex (unpack n) (unpack_weight q s) (fun a => ?_)
  rw [sum_erase_eq_sub (mem_univ _),unpack_total]
  change (unpack n a).2 + subTotal univ (unpack n a).1 - term i (unpack n a).1 =
    (unpack n a).2 + subTotal (univ.erase i) (unpack n a).1
  rw [subTotal,subTotal,sum_erase_eq_sub (mem_univ _),add_sub_assoc]

end Sparse
end EntropySecondOrder.Example
