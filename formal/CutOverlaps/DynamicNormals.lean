import CutOverlaps.DynamicCells

/-! The current normal is the inverse of the prefix isometry
applied to the initial normal. The price read at this normal
must fit a single-block collision list only. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter
open scoped Classical Function
namespace CutOverlaps.Dictionary.Past.Dynamic
open Finset
open Transfer Packet Components Phase
variable {A K : Type*} [Fintype K] [Nonempty A] [Fintype A]
    {s : A → RatioMark K} {c : A → Space K}
    (r : ClockRange s) (norm : Layout.normalized s c)

abbrev Axis (K : Type*) [Fintype K] := {v : Space K // ‖v‖ = 1}

variable {a d : ℕ} {g : Axis K → Word A a → ℝ}

def fits (s : A → RatioMark K) (c : A → Space K) (d : ℕ)
    (g : Axis K → Word A a → ℝ) :=
  ∀ (v : Axis K) (z : Space K),
    (∑ w ∈ univ.filter (compatible s c d v.val z), tolerance (g v w)) ≤ 1

def rotate (s : A → RatioMark K) (u : Axis K) (a : ℕ) : Policy A (Axis K) a :=
  fun i w => ⟨(multiply s (i*a) (extend w)).unitaryPart.symm u.val,
    by rw [LinearIsometryEquiv.norm_map,u.property]⟩

omit [Fintype A] in
theorem normal_at (u : Axis K) (j : ℕ) (x : Path A) :
    (rotate s u a j (block 0 (j*a) x)).val = (multiply s (j*a) x).unitaryPart.symm u.val := by
  change (multiply s (j*a) (extend (block 0 (j*a) x))).unitaryPart.symm u.val = _
  rw [multiply_depends s _ (read_extend _)]

theorem permitted_tree (u : Axis K) (fit : fits s c d g)
    {k m : ℕ} (G : Set (Path A)) (time : ∀ y ∈ G, Natural.L s (m*a) y + d ≤ k)
    (w : Path A) :
    branch g (rotate s u a) (G ∩ projectedCell r norm k u.val w) m := by
  intro i lt x
  let E := G ∩ projectedCell r norm k u.val w
  by_cases live : ∃ y ∈ E, block 0 (i*a) y = block 0 (i*a) x
  · obtain ⟨y,⟨good,cell₁⟩,spell⟩ := live
    let v := rotate s u a i (block 0 (i*a) x)
    let z := project v.val (Natural.code r norm (shift (i*a) y))
    refine ⟨_,fit v z,?_⟩
    rintro t ⟨_,cell₂⟩ sy
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    have fine := (Nat.add_le_add_right (level_order r
      (Nat.mul_le_mul_right a lt.le) y) d).trans (time y good)
    unfold z v
    rw [←spell,normal_at]
    exact next_allowed r norm u.val u.property (sy.trans spell.symm) fine
      ((show (Natural.grid K).cell k (project u.val (Natural.code r norm t)) = _ from cell₂).trans
        (Eq.symm cell₁))
  refine ⟨∅,by simp,fun y hy e => ?_⟩
  exact (live ⟨y,hy,e⟩).elim

variable [MeasurableSpace A] [MeasurableSingletonClass A] (p : Process A)

theorem word_tail (u : Axis K) (fit : fits s c d g)
    {k m : ℕ} {G : Set (Path A)} (meas : MeasurableSet G)
    (time : ∀ y ∈ G, Natural.L s (m*a) y + d ≤ k)
    {t b : ℝ}
    (paid : ∀ y ∈ G, b+t+bill g (rotate s u a) m y ≤ information p (m*a) y) :
    p.law.real {x | bits (p.law.real (projectedCell r norm k u.val x)) < t} ≤
      p.law.real Gᶜ + tolerance b :=
  cheaper g (rotate s u a) p (actualGrid r norm k (⟨u.val,Or.inr u.property⟩ : Mode K))
    G meas m t b (permitted_tree r norm u fit _ time) paid

end CutOverlaps.Dictionary.Past.Dynamic
