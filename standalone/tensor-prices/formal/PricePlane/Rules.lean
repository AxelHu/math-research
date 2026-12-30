module

public import PricePlane.Survival

/-!
# Operational interface for interpreting price bounds

A view gives actual prices of one array with a fixed auxiliary layout.
Each coordinate is at its left endpoint, its right endpoint or its
requested interior position. The same array can have several views.
The interface is local to a single split. It requires upper bounds for
the routes in the two possible placements of the old letter, together
with addition and the independent EPR credit. It contains no convexity,
table splitting, distributional comparison or asymptotic premise.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Plane

universe u

abbrev Sites (I : Type*) := I → Option Bool
abbrev View (I : Type*) := Sites I → ℝ

variable {I : Type*} [DecidableEq I]

def mixed (done : List I) (x : Corner I) : Sites I :=
  fun i => if i ∈ done then none else some (x i)

def proportion (t : I → ℝ) (p : Sites I) (i : I) :=
  match p i with
  | none => t i
  | some false => 0
  | some true => 1

def Covers (P : View I) (done : List I) (T : Table I) : Prop :=
  ∀ x, P (mixed done x) ≤ T x

structure OneStep (G : Geometry I) (n : ℕ) (t : I → ℝ) (lam merge : ℝ)
    (i : I) (k : ℕ) (P : View I) (W : Bool → View I) : Prop where
  same : ∀ b x, W b (mixed [] x) ≤ P (mixed [] x) + G.credit n i k + G.normalize n lam i
  cross : ∀ b p, W b p ≤ P (Function.update p i (some (!b))) +
    G.travel n i k b (proportion t p i) + G.normalize n lam i
  add : ∀ p, P p + G.credit n i k ≤ max (W false p) (W true p) + merge

structure Rules (G : Geometry I) (n : ℕ) (t : I → ℝ) (lam merge : ℝ) where
  reads : {A : Type u} → G.Signal n A → View I → Prop
  split : ∀ {A : Type u} {X : G.Signal n A} {P : View I}, X ≠ 0 → reads X P →
    ∀ i k, k+2 ≤ G.d i ^ n →
      ∃ W, (∀ b, reads (G.part n i k b X) (W b)) ∧ OneStep G n t lam merge i k P W

variable {G : Geometry I} {n : ℕ} {t : I → ℝ} {lam merge : ℝ}
    {i : I} {k : ℕ} {P : View I} {W : Bool → View I} {T : Table I}

theorem preceding {done : List I} (hi : i ∉ done) (x : Corner I)
    (b : Bool) : Function.update (mixed (done ++ [i]) x) i (some b) =
      mixed done (Function.update x i b) := by
  funext j
  by_cases he : j = i
  · subst j
    simp [mixed,hi]
  · simp [mixed,he]

theorem OneStep.endpoint (h : OneStep G n t lam merge i k P W)
    (hc : Covers P [] T) (b : Bool) :
    Covers (W b) [] (G.forkBill (n := n) lam i k b T) := by
  intro x
  have hd := (h.same b x).trans (add_le_add (add_le_add (hc x) le_rfl) le_rfl)
  rw [Geometry.forkBill]
  split
  · rename_i he
    rw [← min_add_add_right]
    refine le_min hd ?_
    have hf : Function.update (mixed [] x) i (some (!b)) =
        mixed [] (Function.update x i (!b)) := by
      funext j
      by_cases hj : j = i
      · subst j
        simp [mixed]
      · simp [mixed,hj]
    have ht : proportion t (mixed [] x) i = if b then 1 else 0 := by
      cases b <;> simp [proportion,mixed,he]
    apply (h.cross b _).trans
    rw [hf,ht]
    exact add_le_add (add_le_add (hc _) le_rfl) le_rfl
  · exact hd

theorem OneStep.interior (h : OneStep G n t lam merge i k P W)
    {done : List I} (hi : i ∉ done) (hc : Covers P done T) (x : Corner I) :
    P (mixed (done ++ [i]) x) ≤ G.blendBill (n := n) lam merge t i k T x := by
  let p := mixed (done ++ [i]) x
  have hb (b : Bool) : W b p ≤ T (Function.update x i (!b)) +
      G.travel n i k b (t i) + G.normalize n lam i := by
    apply (h.cross b p).trans
    rw [show proportion t p i = t i by simp [proportion,p,mixed]]
    unfold p
    rw [preceding hi]
    exact add_le_add (add_le_add (hc _) le_rfl) le_rfl
  rw [Geometry.blendBill,le_sub_iff_add_le,← max_add_add_right]
  exact (h.add p).trans (add_le_add (max_le_max (hb false) (hb true)) le_rfl)

end PhasePrices.Plane
