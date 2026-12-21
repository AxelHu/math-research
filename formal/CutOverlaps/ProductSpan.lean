import CutOverlaps.ComponentTower

/-! Telescoping across actual guard spellings. The metric
compatibility is needed only for the accuracy of the initial
report, not for the construction of Q and Z. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Components

variable {A M : Type*} [Monoid M] [MetricSpace M] {f : A → M} {x y : Path A}
    {n s k : ℕ}

def Compatible (M : Type*) [Monoid M] [MetricSpace M] : Prop :=
  ∀ u v a b : M, dist (u*a) (v*b) ≤ dist u v + dist a b

def part (f : A → M) (j m : ℕ) (x : Path A) := multiply f m (shift j x)

omit [MetricSpace M] in
theorem part_eq {j m : ℕ} (h : block j m x = block j m y) :
    part f j m x = part f j m y := by
  have eq (z : Path A) : block 0 m (shift j z) = block j m z := by
    funext i
    simp [block,shift,add_comm]
  exact multiply_depends f m (by rw [eq,eq,h])

omit [MetricSpace M] in
theorem append_guard (f : A → M) (hs : n ≤ s) (k : ℕ) (x : Path A) :
    multiply f ((k+1)*s) x = multiply f (n+k*s) x * part f (k*s+n) (s-n) x := by
  rw [add_comm n,Nat.succ_mul,part,←multiply_add,add_assoc,Nat.add_sub_of_le hs]

omit [MetricSpace M] in
theorem append_target (f : A → M) (n s k : ℕ) (x : Path A) :
    multiply f (n+k*s) x = multiply f (k*s) x * part f (k*s) n x := by
  rw [add_comm n,multiply_add]
  rfl

theorem joined (ok : Compatible M) (hs : n ≤ s) {ε : ℝ}
    (targets : ∀ j < k+1, dist (part f (j*s) n x) (part f (j*s) n y) ≤ ε)
    (guards : ∀ j < k, block (j*s+n) (s-n) x = block (j*s+n) (s-n) y) :
    dist (multiply f (n+k*s) x) (multiply f (n+k*s) y) ≤ ((k+1:ℕ):ℝ) * ε := by
  induction k with
  | zero => simpa [part] using targets 0 (by omega)
  | succ k ih =>
    have previous := ih (fun j hj => targets j (by omega)) (fun j hj => guards j (by omega))
    have last := targets (k+1) (by omega)
    have middle := part_eq (f := f) (guards k (by omega))
    have u := ok (multiply f (n+k*s) x) (multiply f (n+k*s) y)
      (part f (k*s+n) (s-n) x) (part f (k*s+n) (s-n) y)
    rw [←append_guard f hs,←append_guard f hs,middle,dist_self,add_zero] at u
    rw [append_target,append_target f n s (k+1) y,Nat.cast_succ,add_mul _ _ ε,one_mul]
    exact (ok _ _ _ _).trans (add_le_add (u.trans previous) last)

variable [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {c i : ℕ}

theorem target_close (h : x ∈ ((Q f c n).initial i s k).atPoint y)
    (j : ℕ) (hj : j < k) :
    dist (part f (j*s) n x) (part f (j*s) n y) ≤ tolerance (scale c n i) := by
  unfold part
  rw [Nat.cast_mul]
  exact close_Q (Cells.mem_list.mp h.1 j hj)

theorem initial_accuracy (ok : Compatible M) (hs : n ≤ s) (hk : 0 < k)
    (h : x ∈ ((Q f c n).initial i s k).atPoint y) :
    dist (multiply f (spanLength n s k) x) (multiply f (spanLength n s k) y) ≤
      (k:ℝ) * tolerance (scale c n i) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  exact joined ok hs (target_close h) (fun j hj => Cells.mem_list.mp h.2 j hj)

theorem F₀_accuracy (ok : Compatible M) (hs : n ≤ s) (hc : 0 < c) (hn : 0 < n)
    (h : x ∈ ((Q f c n).initial i s (2^i)).atPoint y) :
    dist (multiply f (spanLength n s (2^i)) x) (multiply f (spanLength n s (2^i)) y) ≤
      tolerance (scale c n i / 2) :=
  (initial_accuracy ok hs (by positivity) h).trans (total_accuracy hc hn i)

end CutOverlaps.Components
