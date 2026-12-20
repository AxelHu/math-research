import WeightedSpectrum.FourFree

/-! Repartition an arbitrary spelling into equal original lengths.
A path retains only the maps of its pieces. Its product determines
the complete map even if none of the spellings are unique. -/

noncomputable section
namespace WeightedSpectrum.Four
open Finset
open scoped Classical

def paths (T : Finset Label) : ℕ → Finset (List Label)
  | 0 => {[]}
  | N+1 => T.biUnion fun x => (paths T N).image (List.cons x)

@[simp] theorem path_cons_iff {T : Finset Label} {N : ℕ}
    {x : Label} {w : List Label} :
    x :: w ∈ paths T (N+1) ↔ x ∈ T ∧ w ∈ paths T N := by
  simp [paths, mem_biUnion, mem_image]

theorem path_spec {T : Finset Label} {N : ℕ} {w : List Label}
    (h : w ∈ paths T N) : w.length = N ∧ ∀ x ∈ w, x ∈ T := by
  induction N generalizing w with
  | zero =>
    have he : w = [] := by simpa [paths] using h
    simp [he]
  | succ N ih =>
    cases w with
    | nil => simp [paths] at h
    | cons x w =>
      obtain ⟨hx,hw⟩ := path_cons_iff.mp h
      obtain ⟨hl,ht⟩ := ih hw
      exact ⟨by simp [hl], fun y hy =>
        (List.mem_cons.mp hy).elim (fun he => he.symm ▸ hx) (ht y)⟩

def pathCost (f : Label → ℝ) (w : List Label) : ℝ := (w.map f).sum

def pathWeight (q : Label → ℝ) (w : List Label) : ℝ := (w.map q).prod

theorem path_total {T : Finset Label} {q : Label → ℝ}
    (hq : ∑ x ∈ T, q x = 1) (N : ℕ) :
    ∑ w ∈ paths T N, pathWeight q w = 1 := by
  induction N with
  | zero => simp [paths, pathWeight]
  | succ N ih =>
    rw [paths, sum_biUnion]
    · refine Eq.trans (b := ∑ x ∈ T, q x * ∑ w ∈ paths T N, pathWeight q w) ?_
        (by rw [ih]; simpa using hq)
      refine sum_congr rfl (fun x _ => ?_)
      rw [mul_sum, sum_image]
      · exact sum_congr rfl (fun _ _ => by simp [pathWeight])
      · exact fun _ _ _ _ h => (List.cons.inj h).2
    · intro x _ y _ hxy
      refine disjoint_left.mpr ?_
      intro w hw hw'
      obtain ⟨_, _, rfl⟩ := mem_image.mp hw
      obtain ⟨_, _, heq⟩ := mem_image.mp hw'
      exact hxy (List.cons.inj heq).1.symm

def join : List Label → Label
  | [] => (1,0)
  | x :: w => (x.1*(join w).1, x.2 + x.1*(join w).2)

namespace System
variable (S : System)

def cut (n : ℕ) : ℕ → Word → List Label
  | 0, _ => []
  | N+1, w => S.output (w.take n) :: cut n N (w.drop n)

theorem cut_spec {w : Word} {n N : ℕ} (h : w.length = n*N) :
    S.cut n N w ∈ paths (S.products n) N ∧ join (S.cut n N w) = S.output w := by
  induction N generalizing w with
  | zero =>
    have he := List.length_eq_zero_iff.mp (show w.length = 0 by simpa using h)
    simp [cut, paths, join, he, output]
  | succ N ih =>
    rw [Nat.mul_succ] at h
    have h1 : (w.take n).length = n := by rw [List.length_take]; omega
    have h2 : (w.drop n).length = n*N := by rw [List.length_drop]; omega
    obtain ⟨ht, he⟩ := ih h2
    rw [cut, path_cons_iff, join, he]
    refine ⟨⟨mem_image_of_mem _ (level_iff.mpr h1), ht⟩, ?_⟩
    have hx := S.append_label (u:=w.take n) (v:=w.drop n) rfl rfl
    rw [List.take_append_drop] at hx
    exact hx.symm

theorem cut_duration {w : Word} {n N : ℕ} (h : w.length = n*N) :
    pathCost (fun x => -Real.log x.1) (S.cut n N w) = -Real.log (S.output w).1 := by
  induction N generalizing w with
  | zero =>
    have he := List.length_eq_zero_iff.mp (show w.length = 0 by simpa using h)
    simp [cut, pathCost, output, he]
  | succ N ih =>
    rw [Nat.mul_succ] at h
    have h2 : (w.drop n).length = n*N := by rw [List.length_drop]; omega
    rw [cut, pathCost, List.map_cons, List.sum_cons, ← pathCost, ih h2]
    have hw := weight_append S.factor (w.take n) (w.drop n)
    rw [List.take_append_drop] at hw
    simp only [output]
    rw [hw, Real.log_mul (weight_pos S.factor_pos _).ne'
      (weight_pos S.factor_pos _).ne', neg_add]

theorem cut_cost (p : Law) {w : Word} {n N : ℕ} (h : w.length = n*N) :
    pathCost (fun x => -Real.log (S.reference p n x)) (S.cut n N w) ≤
      -Real.log (weight p.prob w) := by
  induction N generalizing w with
  | zero =>
    have he := List.length_eq_zero_iff.mp (show w.length = 0 by simpa using h)
    simp [cut, pathCost, he]
  | succ N ih =>
    rw [Nat.mul_succ] at h
    have h1 : (w.take n).length = n := by rw [List.length_take]; omega
    have h2 : (w.drop n).length = n*N := by rw [List.length_drop]; omega
    have hw := weight_append p.prob (w.take n) (w.drop n)
    rw [List.take_append_drop] at hw
    rw [cut, pathCost, List.map_cons, List.sum_cons, ← pathCost, hw,
      Real.log_mul (weight_pos p.pos _).ne' (weight_pos p.pos _).ne', neg_add]
    exact add_le_add (neg_le_neg (Real.log_le_log (weight_pos p.pos _)
      (S.reference_ge p h1 rfl))) (ih h2)

end System
end WeightedSpectrum.Four
