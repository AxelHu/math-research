import PrimeObstruction.Prime
import PrimeObstruction.Directional

/-! # The obstruction for the Cayley table of a plane over a prime field -/

noncomputable section
namespace PrimeObstruction

open Finset Integral

abbrev Row (p : ℕ) := Point p ⊕ Point p

variable {p : ℕ} [Fact p.Prime]

def question (a : Point p) : Row p → Point p
  | .inl x => x
  | .inr x => x+a

def evaluate (U : RowValues p) : Row p → ZMod p := Sum.elim U.1 U.2

omit [Fact p.Prime] in
lemma evaluate_add (U V : RowValues p) :
    evaluate (U+V) = evaluate U + evaluate V := by
  funext x
  cases x <;> rfl

lemma evaluate_smul (U : RowValues p) (c : ZMod p) :
    evaluate (c • U) = c • evaluate U := by
  funext x
  cases x <;> rfl

omit [Fact p.Prime] in
lemma evaluate_graph (f : Values p) (a : Point p) :
    evaluate (f, shift a f) = f ∘ question a := by
  funext x
  cases x <;> rfl

def profile (w : Point p) : Row p → ZMod p :=
  evaluate (diagonal (transverseLine w))

lemma profile_pull (w : Point p) (z : ZMod p) :
    profile w = transverseLine w ∘ question (z • w) := by
  funext i
  cases i with
  | inl x => rfl
  | inr x =>
    change transverseLine w x = transverseLine w (x + z • w)
    simp [transverseLine]
    ring

lemma profile_weight (i : Row p) : Weight p 1 (fun w => profile w i) := by
  have he (x : Point p) : Weight p 1 (fun w => transverseLine w x) := by
    have h := ((Weight.const x.2).fst).sub (Weight.const x.1).snd
    convert h using 1
    funext w
    dsimp [transverseLine]
    ring
  cases i with
  | inl x => exact he x
  | inr x => exact he x

/-- The alternating form indexed by the direction w. -/
def wordForm (l : Signed (Row p)) (w : Point p) : Bracket p where
  toFun U := {
    toFun := fun V => area (p-1) (profile w) (evaluate U) (evaluate V) l
    map_add' := by
      intro V Y
      rw [evaluate_add, area_skew, area_add, neg_add, ← area_skew, ← area_skew]
    map_smul' := by
      intro c V
      rw [evaluate_smul, area_skew, area_scale, ← mul_neg, ← area_skew]
      rfl }
  map_add' := by
    intro U V
    apply LinearMap.ext
    intro V'
    simp [evaluate_add, area_add]
  map_smul' := by
    intro c U
    apply LinearMap.ext
    intro V'
    simp [evaluate_smul, area_scale]

/-- A signed count equal to k times the basic incidence relation over the field. -/
def Multiplicity (k : ZMod p) (l : Signed (Row p)) : Prop :=
  ∀ f : Row p → ZMod p, score l f =
    k * ∑ x : Point p, (f (.inl x) - f (.inr x))

theorem wordForm_laws (hp : 2 < p) {k : ZMod p} {l : Signed (Row p)}
    (hk : Multiplicity k l) (h : ∀ a, Passes (ZMod p) p (question a) l) :
    FormLaws (wordForm l) k where
  weight U V := area_weight profile profile_weight l (evaluate U) (evaluate V)
  skew w U V := area_skew (p-1) (profile w) (evaluate U) (evaluate V) l
  graphs w z U V := by
    change area (p-1) (profile w) (evaluate (U, shift (z • w) U))
      (evaluate (V, shift (z • w) V)) l = 0
    rw [profile_pull w z, evaluate_graph, evaluate_graph]
    have he : Passes (ZMod p) (p-1+1) (question (z • w)) l := by
      rw [Nat.sub_add_cancel (by omega : 1 ≤ p)]
      exact h _
    exact passes_area _ _ he _ _ _
  euler W := by
    let Z : Row p → ZMod p := profile (0,1)
    change area (p-1) Z Z (evaluate W) l = _
    have he : ∀ n ≤ p-1, scalar Z l n = unitSeries (ZMod p) n := by
      unfold Z
      rw [profile_pull _ (0 : ZMod p)]
      have he' : Passes (ZMod p) (p-1+1) (question ((0 : ZMod p) • (0,1) : Point p)) l := by
        rw [Nat.sub_add_cancel (by omega : 1 ≤ p)]
        exact h _
      exact passes_scalar _ _ he' _
    rw [prime_euler hp Z (evaluate W) l he, hk]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    change W.1 x * (transverseLine (0,1) x)^(p-1) -
      W.2 x * (transverseLine (0,1) x)^(p-1) = _
    ring

theorem field_obstruction (hp : 2 < p) {k : ZMod p} {l : Signed (Row p)}
    (hk : Multiplicity k l) (h : ∀ a, Passes (ZMod p) p (question a) l) : k = 0 :=
  (wordForm_laws hp hk h).zero hp

end PrimeObstruction
