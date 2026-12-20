import AnalyticOverlaps.LimitPassage

/-! Actual connected-component reports on a finite set of products.
There is no lower bound on the distance between unequal products as the
length changes. -/

noncomputable section
namespace AnalyticOverlaps.Limit
open AnalyticOverlaps.Slot Finset Real Filter
open scoped Classical Topology

variable {A : Type*} [MetricSpace A] {x y z : A} {d d' : ℝ}

def Joined (d : ℝ) (x y : A) := Relation.ReflTransGen (fun u v => dist u v ≤ d) x y

def component (d : ℝ) (x : A) : Set A := {y | Joined d x y}

lemma Joined.refl (d : ℝ) (x : A) : Joined d x x := Relation.ReflTransGen.refl

lemma Joined.symm (h : Joined d x y) : Joined d y x :=
  Relation.ReflTransGen.symmetric
    (r := fun u v : A => dist u v ≤ d) (by intro u v h; rwa [dist_comm]) h

lemma Joined.trans (h : Joined d x y) (h' : Joined d y z) : Joined d x z :=
  Relation.ReflTransGen.trans h h'

lemma component_eq : component d x = component d y ↔ Joined d x y := by
  constructor
  · intro h
    exact (show y ∈ component d x by rw [h]; exact Joined.refl d y)
  intro h
  ext z
  exact ⟨fun h' => h.symm.trans h', fun h' => h.trans h'⟩

lemma close_component (h : dist x y ≤ d) : component d x = component d y :=
  component_eq.mpr (Relation.ReflTransGen.single h)

lemma component_refines (h : d ≤ d') :
    Refines (component d (A := A)) (component d') := by
  intro x y he
  exact component_eq.mpr (Relation.ReflTransGen.mono
    (fun _ _ h' => le_trans h' h) (component_eq.mp he))

/-- A chain which leaves a closed ball meets the first exterior shell. -/
lemma Joined.shell (h : Joined d x y) {t : ℝ} (ht : 0 ≤ t) (hy : t < dist x y) :
    ∃ z : A, t < dist x z ∧ dist x z ≤ t+d := by
  unfold Joined at h
  induction h with
  | refl => simp at hy; linarith
  | @tail b c _ he ih =>
    rcases lt_or_ge t (dist x b) with hb|hb
    · exact ih hb
    exact ⟨c, hy, (dist_triangle x b c).trans (add_le_add hb he)⟩

variable [Fintype A]

/-- Count disjoint shells along a chain. No choice of a shortest
path and no enumeration of the points in a component are needed. -/
lemma component_diameter (hd : 0 ≤ d) (h : component d x = component d y) :
    dist x y ≤ (Fintype.card A : ℝ) * d := by
  by_contra! hf
  have hs (i : Fin (Fintype.card A + 1)) :
      ∃ z : A, (i.val : ℝ)*d < dist x z ∧ dist x z ≤ (i.val : ℝ)*d+d := by
    have hi : (i.val : ℝ) ≤ Fintype.card A := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    exact (component_eq.mp h).shell (by positivity)
      ((mul_le_mul_of_nonneg_right hi hd).trans_lt hf)
  choose f hlow hupp using hs
  have sep (i j : Fin (Fintype.card A + 1)) (hlt : i < j) : f i ≠ f j := by
    have hij : (i.val : ℝ)+1 ≤ j.val := by
      exact_mod_cast (show i.val+1 ≤ j.val from hlt)
    have hle := mul_le_mul_of_nonneg_right hij hd
    rw [add_mul, one_mul] at hle
    have hlt' := (hupp i).trans_lt (hle.trans_lt (hlow j))
    exact fun he => (lt_irrefl _ (he ▸ hlt'))
  have hinj : Function.Injective f := by
    intro i j he
    rcases lt_trichotomy i j with h'|h'|h'
    · exact False.elim (sep i j h' he)
    · exact h'
    · exact False.elim (sep j i h' he.symm)
  have hcount := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_fin] at hcount
  omega

/-- Every fixed finite set eventually separates. -/
lemma components_exact {δ : ℕ → ℝ} (ht : Tendsto δ atTop (𝓝 0)) :
    ∀ᶠ r in atTop, Function.Injective (component (A := A) (δ r)) := by
  have sep : ∀ᶠ r in atTop, ∀ x y : A, dist x y ≤ δ r → x = y := by
    apply eventually_all.mpr
    intro x
    apply eventually_all.mpr
    intro y
    by_cases h : x = y
    · exact Eventually.of_forall (fun _ _ => h)
    filter_upwards [ht.eventually (gt_mem_nhds (dist_pos.mpr h))]
      with r hr using fun he => False.elim (not_le_of_gt hr he)
  filter_upwards [sep] with r hr
  intro x y he
  have h := component_eq.mp he
  clear he
  unfold Joined at h
  induction h with
  | refl => rfl
  | tail _ h ih => exact ih.trans (hr _ _ h)

end AnalyticOverlaps.Limit
