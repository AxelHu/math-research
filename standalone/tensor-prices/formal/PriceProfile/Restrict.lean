module

public import PriceProfile.Relabel

/-!
# Restricting one ambient iterated integral to labeled boxes

The active coordinates are integrated over a smaller rectangle. The
inactive coordinates still carry their interval indicators. This
invariant lets us integrate finite sums of such terms on one ambient
box, checking integrability at each step. Half-open intervals agree
with the convention used by the one-dimensional interval integral.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Profile

open Function Finset MeasureTheory

variable {ι : Type*} [DecidableEq ι]

/-- Remaining interval conditions after integrating all coordinates in L. -/
def outside (a b : Point ι) (L : List ι) : Set (Point ι) :=
  {x | ∀ i, i ∉ L → x i ∈ Set.Ioc (a i) (b i)}

def clipped (a b : Point ι) (L : List ι) (G : FieldOn ι) : FieldOn ι :=
  (outside a b L).indicator (rectangle a b L G)

theorem outside_update {i : ι} {L : List ι} (hi : i ∉ L)
    (a b x : Point ι) (t : ℝ) :
    update x i t ∈ outside a b L ↔
      x ∈ outside a b (i :: L) ∧ t ∈ Set.Ioc (a i) (b i) := by
  constructor
  · intro he
    refine ⟨fun j hj => ?_,?_⟩
    have hne : j ≠ i ∧ j ∉ L := by simpa only [List.mem_cons,not_or] using hj
    simpa only [update_of_ne hne.1] using he j hne.2
    simpa only [update_self] using he i hi
  rintro ⟨hx,ht⟩ j hj
  by_cases he : j = i
  · subst j
    simpa only [update_self] using ht
  rw [update_of_ne he]
  exact hx j (by simp [he,hj])

variable {c d : ℝ} {F G : FieldOn ι} {i : ι} {L : List ι}

/-- One coordinate of the indicator is absorbed into the limits of the
integral. Continuity here concerns the integral over the tail, supplied
by the derivative chain and the corner-difference formula. -/
theorem Mixed.clip_step (h : Mixed (i :: L) F G) (hn : (i :: L).Nodup)
    (a b : Point ι) (hab : c ≤ a i ∧ a i ≤ b i ∧ b i ≤ d) (x : Point ι) :
    IntervalIntegrable (fun t => clipped a b L G (update x i t)) volume c d ∧
    (∫ t in c..d, clipped a b L G (update x i t)) = clipped a b (i :: L) G x := by
  obtain ⟨hi,hL⟩ := List.nodup_cons.mp hn
  obtain ⟨H,hH,hG⟩ := h
  have hcd := hab.1.trans (hab.2.1.trans hab.2.2)
  let v := fun t => rectangle a b L G (update x i t)
  have hv : Continuous v := by
    unfold v
    rw [hG.integral hL]
    exact (hH.differences a b hi).continuous x
  by_cases hx : x ∈ outside a b (i :: L)
  · have he : (fun t => clipped a b L G (update x i t)) =
        (Set.Ioc (a i) (b i)).indicator v := by
      classical
      funext t
      simp only [clipped,Set.indicator_apply,outside_update hi,hx,true_and,v]
    rw [he,intervalIntegrable_iff_integrableOn_Ioc_of_le hcd]
    refine ⟨hv.integrableOn_Ioc.indicator measurableSet_Ioc,?_⟩
    rw [intervalIntegral.integral_of_le hcd,setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc hab.1 hab.2.2),clipped,
      Set.indicator_of_mem hx,rectangle,intervalIntegral.integral_of_le hab.2.1]
  have he : (fun t => clipped a b L G (update x i t)) = fun _ => 0 := by
    funext t
    apply Set.indicator_of_notMem
    exact fun ht => hx ((outside_update hi a b x t).mp ht).1
  rw [he,clipped,Set.indicator_of_notMem hx]
  exact ⟨intervalIntegrable_const,by simp⟩

/-- Finite box decomposition before any disjointness assumption. -/
theorem Mixed.clip_sum {J : Type*} (h : Mixed L F G) (hn : L.Nodup)
    (s : Finset J) (a b : J → Point ι)
    (hab : ∀ j ∈ s, ∀ k, c ≤ a j k ∧ a j k ≤ b j k ∧ b j k ≤ d) (x : Point ι) :
    rectangle (fun _ => c) (fun _ => d) L
      (fun z => ∑ j ∈ s, clipped (a j) (b j) [] G z) x =
      ∑ j ∈ s, clipped (a j) (b j) L G x := by
  induction L generalizing F x with
  | nil => rfl
  | cons i L ih =>
    have he (j) (hj : j ∈ s) := h.clip_step hn (a j) (b j) (hab j hj i) x
    obtain ⟨H,_,hG⟩ := h
    rw [rectangle]
    simp only [ih hG (List.nodup_cons.mp hn).2]
    rw [intervalIntegral.integral_finsetSum (fun j hj => (he j hj).1)]
    exact sum_congr rfl fun j hj => (he j hj).2

theorem clipped_full {L : List ι} [Fintype ι] (ha : L.toFinset = univ)
    (a b x : Point ι) (G : FieldOn ι) :
    clipped a b L G x = rectangle a b L G x := by
  apply Set.indicator_of_mem
  intro i hi
  exact (hi (List.mem_toFinset.mp (by rw [ha]; exact mem_univ _))).elim

end PhasePrices.Profile
