import HolomorphicOverlaps.PlaneTwoTests

/-!
# Input disks, their enlargements and the allowed subfamilies
-/

noncomputable section
namespace HolomorphicOverlaps
open Set Metric Filter Topology

structure Layout (κ : Type*) where
  center : κ → ℂ
  radius : κ → ℝ

namespace Layout

variable {κ : Type*} {A : Layout κ} {p : ℂ} {R e : ℝ}

def disk (A : Layout κ) (i : κ) (e : ℝ) := closedBall (A.center i) (A.radius i + e)

def family (A : Layout κ) (t : κ) (e : ℝ) (j : {i // i ≠ t}) := A.disk j.val e

def allowed (A : Layout κ) (t : κ) (e : ℝ) := ⋃ j, A.family t e j

structure Room (A : Layout κ) (p : ℂ) (R e : ℝ) : Prop where
  pos : ∀ i, 0 < A.radius i
  inside : ∀ i, A.disk i e ⊆ ball p R
  apart : ∀ i j, i ≠ j → Disjoint (A.disk i e) (A.disk j e)

lemma disk_mono (A : Layout κ) (j : κ) {e' : ℝ} (he : e ≤ e') :
    A.disk j e ⊆ A.disk j e' := closedBall_subset_closedBall (by linarith)

lemma Room.center (ha : A.Room p R e) (he : 0 ≤ e) (i : κ) : A.center i ∈ A.disk i e :=
  mem_closedBall_self (add_nonneg (ha.pos i).le he)

lemma Room.center_mem (ha : A.Room p R e) (he : 0 ≤ e) (i : κ) : A.center i ∈ ball p R :=
  ha.inside i (ha.center he i)

lemma Room.smaller (ha : A.Room p R e) {e' : ℝ} (he : e' ≤ e) : A.Room p R e' :=
  ⟨ha.pos, fun i => (A.disk_mono i he).trans (ha.inside i),
    fun i j h => (ha.apart i j h).mono (A.disk_mono i he) (A.disk_mono j he)⟩

lemma Room.packing (ha : A.Room p R e) (he : 0 ≤ e) (t : κ) : Packing (A.family t e) :=
  ⟨fun j => ⟨_, _, add_nonneg (ha.pos j.val).le he, rfl⟩,
    fun i j hij => ha.apart i.val j.val (fun h => hij (Subtype.ext h))⟩

lemma Room.exclude (ha : A.Room p R e) (he : 0 ≤ e) (t : κ) :
    A.center t ∉ A.allowed t e := by
  intro h
  obtain ⟨i, hi⟩ := mem_iUnion.mp h
  exact disjoint_left.mp (ha.apart i.val t i.property) hi (ha.center he t)

lemma Room.bounds (ha : A.Room p R e) (t : κ) : A.allowed t e ⊆ closedBall p R :=
  iUnion_subset fun j => (ha.inside j.val).trans ball_subset_closedBall

lemma into_allowed (A : Layout κ) {i t : κ} (hi : i ≠ t) (e : ℝ) :
    A.disk i e ⊆ A.allowed t e :=
  subset_iUnion (A.family t e) ⟨i, hi⟩

lemma allowed_mono (A : Layout κ) (t : κ) {e' : ℝ} (he : e ≤ e') :
    A.allowed t e ⊆ A.allowed t e' :=
  iUnion_mono fun j => A.disk_mono j.val he

lemma allowed_thicken (A : Layout κ) (t : κ) {x : ℂ} (hx : x ∈ A.allowed t e)
    (r : ℝ) : closedBall x r ⊆ A.allowed t (e + r) := by
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  intro z hz
  apply A.into_allowed i.property
  rw [disk, mem_closedBall]
  have hdist : dist x (A.center i.val) ≤ A.radius i.val + e := mem_closedBall.mp hi
  linarith [dist_triangle z x (A.center i.val), mem_closedBall.mp hz]

lemma Room.enlarge [Finite κ] (ha : A.Room p R 0) :
    ∀ᶠ e : ℝ in 𝓝[>] 0, A.Room p R e := by
  have ih : ∀ᶠ e : ℝ in 𝓝[>] 0, ∀ i, A.disk i e ⊆ ball p R := by
    apply eventually_all.mpr
    intro i
    have hv : closedBall (A.center i) (A.radius i) ⊆ ball p R := by
      simpa [disk] using ha.inside i
    obtain ⟨r, hr, hr'⟩ := (isCompact_closedBall _ _).exists_cthickening_subset_open
      isOpen_ball hv
    rw [cthickening_closedBall hr.le (ha.pos i).le] at hr'
    filter_upwards [Ioo_mem_nhdsGT hr] with e he
    exact (closedBall_subset_closedBall (by linarith [he.2] :
      A.radius i + e ≤ r + A.radius i)).trans hr'
  have hh : ∀ᶠ e : ℝ in 𝓝[>] 0, ∀ i j, i ≠ j → Disjoint (A.disk i e) (A.disk j e) := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases hij : i = j
    · exact Eventually.of_forall (fun _ h => (h hij).elim)
    have hv := (disjoint_closedBall_closedBall_iff
      (add_nonneg (ha.pos i).le le_rfl) (add_nonneg (ha.pos j).le le_rfl)).mp (ha.apart i j hij)
    let r := (dist (A.center i) (A.center j) - A.radius i - A.radius j) / 2
    have hr : 0 < r := by unfold r; linarith
    filter_upwards [Ioo_mem_nhdsGT hr] with e he _
    apply (disjoint_closedBall_closedBall_iff
      (add_nonneg (ha.pos i).le he.1.le) (add_nonneg (ha.pos j).le he.1.le)).mpr
    unfold r at he
    linarith [he.2]
  filter_upwards [ih, hh] with _ hi hd
  exact ⟨ha.pos, hi, hd⟩

end Layout
end HolomorphicOverlaps
