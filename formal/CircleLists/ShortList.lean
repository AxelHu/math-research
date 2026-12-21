import CircleLists.TreeBound

/-! Combine real-frequency bands, integer labels and the weighted estimate.
The result bounds the number of unit intervals, with no assumption on how
the retained set is distributed inside the product of the patches. -/
noncomputable section
open Finset
namespace CircleLists
variable {I X Y : Type*}

theorem sum_classes [Fintype I] {D : Type*} [Fintype D] [DecidableEq D]
    (colour : I → D) {a : ℝ}
    (h : ∀ d, (Fintype.card {i // colour i = d} : ℝ) * a^2 ≤ 8) :
    (Fintype.card I : ℝ) * a ^ 2 ≤ (Fintype.card D : ℝ) * 8 := by
  have hu := sum_le_sum (s := univ) (fun d _ => h d)
  have he : ∑ d, (Fintype.card {i // colour i = d} : ℝ) = Fintype.card I := by
    simpa using Fintype.sum_fiberwise colour (fun _ => (1 : ℝ))
  rw [← sum_mul, he] at hu
  simpa using hu

variable [Fintype I] [Fintype X] [Fintype Y]

/-- Each integer in m labels a different unit interval. There are at most
T macroblocks of width H, and the line estimate is required only for
frequencies a distance between L-1 and H apart. -/
theorem short_list
    {w : X → ℝ} {v : Y → ℝ} {P : I → X × Y → ℂ} {V : X × Y → ℂ}
    {p : X × Y → ℕ → ℝ} {r : I → ℝ} {m : I → ℕ}
    {b n L H T : ℕ} {a u : ℝ}
    (hb : 0 < b) (hH : 0 < H) (hL : 0 < L)
    (hc : ∀ i, m i < b^n) (hd : ∀ i, m i < T*H)
    (hr : ∀ i, UnitCell (m i) (r i)) (hinj : Function.Injective m)
    (hw : ∀ x, 0 ≤ w x) (hm : ∑ x, w x ≤ 1)
    (hv : ∀ y, 0 ≤ v y) (hn : ∑ y, v y ≤ 1)
    (hP : ∀ i z, ‖P i z‖ = 1) (hV : ∀ z, ‖V z‖ ≤ 1)
    (hcut : Cutoffs V p n)
    (ha : 0 < a) (hu : 0 ≤ u) (hu' : 8 * u ≤ a ^ 2)
    (ht : LocalTests w v P p r b n L H u)
    (f : I → X → ℂ) (g : I → Y → ℂ)
    (hf : ∀ i, energy w (f i) ≤ 1) (hg : ∀ i, energy v (g i) ≤ 1)
    (h : ∀ i, a ≤ ∑ z, product w v z * (test P f g i z * V z).re) :
    (Fintype.card I : ℝ) * a ^ 2 ≤ T * (L * (3 : ℝ) ^ n) * 8 := by
  let D := Fin T × Fin L × (Fin n → Fin 3)
  let colour : I → D := fun i =>
    (⟨m i / H, (Nat.div_lt_iff_lt_mul hH).mpr (hd i)⟩,
     ⟨m i % L, Nat.mod_lt _ hL⟩,
     fun k => ⟨tagAt m b k.val i % 3, Nat.mod_lt _ (by norm_num)⟩)
  have hD : (Fintype.card D : ℝ) = T * (L * (3 : ℝ)^n) := by
    simp [D]
  rw [← hD]
  apply sum_classes colour
  intro d
  let J := {i // colour i = d}
  let e : J → I := Subtype.val
  have he : Function.Injective e := Subtype.val_injective
  have hcol (i j : J) : colour i.val = colour j.val := i.property.trans j.property.symm
  have hl : LocalTests w v (P ∘ e) p (r ∘ e) b n L H u := by
    intro i j hij
    exact ht (e i) (e j) (he.ne hij)
  refine tree_bound (m := m ∘ e) hb hH (fun i => hc (e i)) (fun i => hr (e i))
    (hinj.comp he) ?_ ?_ ?_ hw hm hv hn (fun i => hP (e i)) hV hcut
    ha hu hu' hl (f ∘ e) (g ∘ e) (fun i => hf (e i)) (fun i => hg (e i))
    (fun i => h (e i))
  · intro i j
    exact congrArg (fun a : D => a.1.val) (hcol i j)
  · intro i j
    exact congrArg (fun a : D => a.2.1.val) (hcol i j)
  · intro i j k hk
    exact congrArg (fun a : D => (a.2.2 ⟨k, hk⟩).val) (hcol i j)
end CircleLists
