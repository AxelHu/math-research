import CutOverlaps.HistoryVarDecode
import CutOverlaps.HistoryRouteExact

/-! The histogram is enough to read the slope. Its alphabet and
the arithmetic colors together have subexponential cost. -/

noncomputable section
open Set Filter Topology MeasureTheory
open MobiusOverlaps.Cuts (Word Path block)
open scoped Classical InnerProductSpace
namespace CutOverlaps.History.Sets.Variation
open Cells Tail Sim Module Guard

variable {A B : Type*} {q : Frame A} {w u : List A} {x : Index}
    {K : Set ℂ} {V : Submodule ℝ ℂ} {n m : ℕ} {r : Schedule A}

open Dictionary
variable [Fintype A] {G : Set Index} {k : ℕ} {W : B → List A}

abbrev Message (A : Type*) (n k : ℕ) := (A → Fin (n+1)) × Color n k

theorem messages (ctrl : r.Controls q G k (fun z => z = 0))
    (ready : x ∈ G) (hw : ∀ i, W i ∈ r.W x.2) :
    ∃ tag : B → Message A (r.n x.2) k, Channels r q G (fun _ => x) W tag := by
  obtain ⟨tag,good⟩ := ctrl x ready
  have len (i) (a : A) : (W i).count a ≤ r.n x.2 :=
    (List.count_le_length).trans_eq (r.len _ _ (hw i))
  let hist := fun i a => (⟨(W i).count a,Nat.lt_succ_of_le (len i a)⟩ : Fin (r.n x.2 + 1))
  refine ⟨fun i => (hist i,tag (W i)),fun _ => ready,hw,?_⟩
  intro i j h
  have perm : (W i).Perm (W j) :=
    List.perm_iff_count.mpr fun a => congrArg Fin.val (congrFun (congrArg Prod.fst h) a)
  refine ⟨rfl,(perm.map q.a).prod_eq,?_⟩
  intro clash
  have z := good _ (hw i) _ (hw j) (congrArg Prod.snd h) clash
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp z).resolve_right
    (mul_ne_zero (nonzero _ _) (nonzero _ _)))

theorem message_price (A : Type*) [Fintype A] (k : ℕ) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      Real.log (Fintype.card (Message A n k)) / Real.log 2 ≤ ε*n := by
  have two : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (poly (Fintype.card A + k) (mul_pos pos two))] with n h
  have eq : Fintype.card (Message A n k) = (n+1)^(Fintype.card A+k) := by
    simp [Message,Color,pow_add]
  rw [eq,Nat.cast_pow,Nat.cast_add,Nat.cast_one,div_le_iff₀ two]
  have le := Real.log_le_log (by positivity) h
  rw [Real.log_exp] at le
  exact le.trans_eq (by ring)

end CutOverlaps.History.Sets.Variation
