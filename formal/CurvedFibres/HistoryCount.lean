import CurvedFibres.Spatial

/-!
# A finite history alphabet

At resolution u, the first ceil(u log 2 / a) blocks are revealed. The
alphabet of one revealed block can be a disjoint union of non-special
linear parts and the actual digits from the special packet.
-/

open Real MeasureTheory TopologicalSpace

noncomputable section

namespace CurvedFibres

def depth (a : ℝ) (u : ℕ) : ℕ := ⌈(u : ℝ) * log 2 / a⌉₊

def historyRate (K a : ℝ) : ℝ := log 2 * log K / a

theorem mesh_exp (u : ℕ) : mesh u = exp ((u : ℝ) * (-log 2)) := by
  rw [Real.exp_nat_mul, exp_neg, exp_log (by norm_num : (0 : ℝ) < 2)]
  simp [mesh]

theorem depth_tail {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) (hr : t ≤ exp (-a))
    (u : ℕ) : t ^ depth a u ≤ mesh u := by
  refine (pow_le_pow_left₀ ht hr _).trans ?_
  rw [← exp_nat_mul, mesh_exp, exp_le_exp]
  have he : (u : ℝ) * log 2 / a ≤ depth a u := Nat.le_ceil _
  linarith [(div_le_iff₀ ha).mp he]

theorem depth_count {a K : ℝ} (ha : 0 < a) (hK : 1 ≤ K) (u : ℕ) :
    K ^ depth a u ≤ K * exp (historyRate K a) ^ u := by
  have hk : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have he : (depth a u : ℝ) ≤ u * log 2 / a + 1 :=
    (Nat.ceil_lt_add_one (div_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by norm_num))) ha.le)).le
  calc
    _ = exp ((depth a u : ℝ) * log K) := by rw [exp_nat_mul, exp_log hk]
    _ ≤ exp (((u : ℝ) * log 2 / a + 1) * log K) :=
      exp_le_exp.mpr (mul_le_mul_of_nonneg_right he (log_nonneg hK))
    _ = _ := by
      rw [show ((u : ℝ) * log 2 / a + 1) * log K =
          log K + (u : ℝ) * historyRate K a by unfold historyRate; ring]
      rw [exp_add, exp_log hk, exp_nat_mul]

variable {I H A Y : Type*}

def history (label : ℕ → H → I) (m : ℕ) (h : H) : List I :=
  List.ofFn (fun j : Fin m => label j h)

def histories (I : Type*) [Fintype I] [DecidableEq I] (m : ℕ) : Finset (List I) :=
  (Finset.univ : Finset (Fin m → I)).image List.ofFn

theorem history_mem [Fintype I] [DecidableEq I] (label : ℕ → H → I) (m : ℕ) (h : H) :
    history label m h ∈ histories I m :=
  Finset.mem_image_of_mem List.ofFn (Finset.mem_univ _)

theorem histories_le [Fintype I] [DecidableEq I] {a : ℝ} (ha : 0 < a)
    (hI : 1 ≤ (Fintype.card I : ℝ)) (u : ℕ) :
    ((histories I (depth a u)).card : ℝ) ≤
      (Fintype.card I : ℝ) * exp (historyRate (Fintype.card I) a) ^ u := by
  apply le_trans _ (depth_count ha hI u)
  have h : (histories I (depth a u)).card ≤ Fintype.card I ^ depth a u := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  exact_mod_cast h

namespace Split

variable [MeasurableSpace H] [MeasurableSpace A] [NormedAddCommGroup Y] [MeasurableSpace Y]
  (M : Split H A Y)

/-- At position i only labels through i and the independent main sample
are used. A revealed special digit is included in its current label. -/
def Adapted (label : ℕ → H → I) : Prop :=
  ∀ i h k, (∀ j ≤ i, label j k = label j h) →
    M.sparse i k = M.sparse i h ∧ ∀ a, M.main i (k, a) = M.main i (h, a)

theorem matches_history {label : ℕ → H → I} (hlabel : M.Adapted label) (m : ℕ) :
    M.Matches (history label m) m := by
  intro h k he i hi
  have hh : (fun j : Fin m => label j k) = (fun j : Fin m => label j h) :=
    List.ofFn_inj.mp he
  exact hlabel i h k fun j hj => congrFun hh ⟨j, lt_of_le_of_lt hj hi⟩

end Split

end CurvedFibres
