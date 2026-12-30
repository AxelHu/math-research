module

public import PriceWitt.Projective
public import PriceDescent.TwoColor
public import PricePolar.Pullback

/-! Additive transport for locality and degree, on arbitrary finite lists of letters. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Attain

open PhasePrices.Polar PhasePrices.Witt.Path Finset
open scoped Classical

variable {G H G' H' T : Type*} [AddCommGroup G] [AddCommGroup H]
  [AddCommGroup G'] [AddCommGroup H'] [AddCommGroup T]
variable {I J : Type*} [Fintype I] [Fintype J]
variable {L : I → G →+ H} {L' : J → G' →+ H'}
variable {f g : G → UnitAddCircle} {n m d r : ℕ}

def Joint (L : I → G →+ H) (s : ℕ) (f : G → UnitAddCircle) : Prop :=
  Local (fun i => axes s (L i)) (dd s f)

def Exact (L : I → G →+ H) (f : G → UnitAddCircle) (r n : ℕ) : Prop :=
  Gap L f r n ∧ ¬ Joint L r f

/-- Every target letter can be recovered from one letter of the source.
No linearity assumption is made on the recovery function. -/
def Reads (L : I → G →+ H) (U : G → G') (M : J → G' →+ H') : Prop :=
  ∀ j, ∃ (i : I) (v : H → H'), ∀ x, M j (U x) = v (L i x)

theorem local_zero (L : I → G →+ H) : Local L (0 : G → UnitAddCircle) :=
  ⟨0,fun _ => by simp⟩

theorem Reads.pull {U : G → G'} (h : Reads L U L') {g : G' → UnitAddCircle}
    (hg : Local L' g) : Local L (g ∘ U) := by
  obtain ⟨f,hf⟩ := hg
  have hh (j : J) : Local L (fun x => f j (L' j (U x))) := by
    obtain ⟨i,v,hv⟩ := h j
    simp_rw [hv]
    exact Local.single i (fun t => f j (v t))
  rw [show g ∘ U = fun x => ∑ j, f j (L' j (U x)) from funext fun x => hf _]
  exact local_sum hh

omit [Fintype I] [Fintype J] in
theorem Reads.axes {U : G →+ G'} (h : Reads L U L') (d : ℕ) :
    Reads (fun i => Polar.axes d (L i)) (Polar.axes d U) (fun j => Polar.axes d (L' j)) := by
  intro j
  obtain ⟨i,v,hv⟩ := h j
  exact ⟨i,fun x k => v (x k), fun x => funext fun k => hv (x k)⟩

theorem Joint.pull {U : G →+ G'} (h : Reads L U L')
    {g : G' → UnitAddCircle} (hg : Joint L' d g) : Joint L d (g ∘ U) := by
  have he : dd d (g ∘ U) = (dd d g) ∘ axes d U := funext fun x => dd_pullback g U x
  unfold Joint
  rw [he]
  exact (h.axes d).pull hg

theorem degree_pull (U : G →+ G') {g : G' → UnitAddCircle}
    (h : DegreeLT d g) : DegreeLT d (g ∘ U) := by
  intro a v
  rw [eval_pullback, map_mul, push_pt, map_prod]
  simp_rw [push_step]
  exact h _ _

theorem degree_mono (h : DegreeLT (d+1) f) (hd : d ≤ n) : DegreeLT (n+1) f := by
  exact (degree_iff _).mpr fun x hx =>
    (degree_iff _).mp h x (Ideal.pow_le_pow_right (Nat.succ_le_succ hd) hx)

theorem eval_add (f g : G → UnitAddCircle) : eval (f+g) = eval f + eval g :=
  eval_ext fun x => by simp

theorem degree_add (hf : DegreeLT n f) (hg : DegreeLT n g) : DegreeLT n (f+g) := by
  intro a v
  rw [eval_add, LinearMap.add_apply, hf a v, hg a v, zero_add]

theorem Joint.add (hf : Joint L n f) (hg : Joint L n g) : Joint L n (f+g) := by
  have he : dd n (f+g) = dd n f + dd n g := by
    funext x
    simp only [dd, eval_add, LinearMap.add_apply, Pi.add_apply]
  unfold Joint
  rw [he]
  exact Local.add hf hg

theorem Joint.of_degree (L : I → G →+ H) (h : DegreeLT n f) : Joint L n f := by
  have he : dd n f = 0 := funext fun v => by simpa [dd] using h 0 v
  unfold Joint
  rw [he]
  exact local_zero _

private theorem split_first (f : G → UnitAddCircle) (x : Fin (d+2) → G) :
    let w := fun j : Fin d => x j.succ.succ
    dd (d+2) f x = dd (d+1) f (Fin.cons (x 0 + x 1) w) -
      dd (d+1) f (Fin.cons (x 0) w) - dd (d+1) f (Fin.cons (x 1) w) := by
  dsimp only [dd]
  have hs (a b : G) : step ℤ a * step ℤ b = step ℤ (a+b) - step ℤ a - step ℤ b := by
    simp only [step, pt_sum]
    ring
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  rw [← mul_assoc, hs, sub_mul, sub_mul, map_sub, map_sub]
  rfl

theorem Joint.succ (hf : Joint L (d+1) f) : Joint L (d+2) f := by
  obtain ⟨u,hu⟩ := hf
  refine ⟨fun i x =>
    let w := fun j : Fin d => x j.succ.succ
    u i (Fin.cons (x 0+x 1) w) - u i (Fin.cons (x 0) w) - u i (Fin.cons (x 1) w),
    fun x => ?_⟩
  dsimp only
  rw [split_first]
  simp_rw [hu, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  have he (a : G) : axes (d+1) (L i) (Fin.cons a (fun j => x j.succ.succ)) =
      Fin.cons (L i a) (fun j : Fin d => L i (x j.succ.succ)) := by
    funext j
    change L i (Fin.cons (α := fun _ => G) a (fun j : Fin d => x j.succ.succ) j) = _
    cases j using Fin.cases <;> simp
  rw [he, he, he, map_add]
  rfl

theorem Joint.mono (hf : Joint L (d+1) f) (h : d ≤ n) : Joint L (n+1) f := by
  induction n, h using Nat.le_induction with
  | base => exact hf
  | succ _ _ ih => exact ih.succ

theorem Joint.of_local (hf : Local L f) (n : ℕ) : Joint L n f := by
  exact dd_local L L (fun _ : Fin n => AddMonoidHom.id G) (fun _ _ => id)
    (fun _ _ _ => rfl) f hf

theorem joint_of_lower (h : ∃ g, Local L g ∧ DegreeLT n (f-g)) : Joint L n f := by
  obtain ⟨g,hg,hd⟩ := h
  simpa using (Joint.of_degree L hd).add (Joint.of_local hg n)

theorem Exact.joint_min (h : Exact L f r n) {s : ℕ} (hs : Joint L (s+1) f) : r ≤ s := by
  by_contra! he
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_lt_of_lt he))
  exact h.2 (hs.mono (by omega))

/-- Pass to a larger input with a section, provided all original letters
are recovered and no extra information appears on restriction. -/
theorem gap_pull (U : G →+ G') (V : G' →+ G) (hu : Reads L U L') (hv : Reads L' V L)
    (hs : ∀ x, U (V x) = x) {g : G' → UnitAddCircle} (hg : Gap L' g d n) :
    Gap L (g ∘ U) d n := by
  refine ⟨Joint.pull hu hg.1, degree_pull U hg.2.1, ?_⟩
  rintro ⟨h,hh,hd⟩
  apply hg.2.2
  refine ⟨h ∘ V,hv.pull hh,?_⟩
  have he : (g ∘ U - h) ∘ V = g - h ∘ V := by funext x; simp [hs]
  rw [← he]
  exact degree_pull V hd

end PhasePrices.Attain
