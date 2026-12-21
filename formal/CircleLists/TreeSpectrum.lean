import CircleLists.Spectral
import CircleLists.TreeBound

/-! Spectral estimates for the real-frequency bands determined by
the integer labels. Repeated labels allow multiplicities. -/
noncomputable section
open Finset
namespace CircleLists
variable {I X Y : Type*} [Fintype I] [Fintype X] [Fintype Y]

theorem tree_excess
    {w : X → ℝ} {v : Y → ℝ} {P : I → X × Y → ℂ} {V : X × Y → ℂ}
    {p : X × Y → ℕ → ℝ} {r : I → ℝ} {m : I → ℕ}
    {b n L H : ℕ} {s : I → ℝ} {u : ℝ}
    (hb : 0 < b) (hH : 0 < H)
    (hc : ∀ i, m i < b^n) (hr : ∀ i, UnitCell (m i) (r i))
    (hwid : ∀ i j, m i / H = m j / H) (hres : ∀ i j, m i % L = m j % L)
    (hcol : ∀ i j k, k < n → tagAt m b k i % 3 = tagAt m b k j % 3)
    (hw : ∀ x, 0 ≤ w x) (hm : ∑ x, w x ≤ 1)
    (hv : ∀ y, 0 ≤ v y) (hn : ∑ y, v y ≤ 1)
    (hP : ∀ i z, ‖P i z‖ = 1) (he : ∀ i j, m i = m j → P i = P j)
    (hV : ∀ z, ‖V z‖ ≤ 1)
    (hcut : Cutoffs V p n)
    (hs : ∀ i, 0 ≤ s i) (hu : 0 ≤ u)
    (ht : LocalTests w v P p r b n L H u)
    (f : I → X → ℂ) (g : I → Y → ℂ)
    (hf : ∀ i, energy w (f i) ≤ 1) (hg : ∀ i, energy v (g i) ≤ 1)
    (ho : orthogonalOn w m f)
    (h : ∀ i, s i ≤ ∑ z, product w v z * (test P f g i z * V z).re) :
    ∑ i, s i ^ 2 ≤ 4 * (1 + u * (Fintype.card I : ℝ)) := by
  refine spectral_excess (K := screens p m b n) hw hm hv hn hP he hV ?_ ?_ ?_
    hs hu ?_ f g hf hg ho h
  · exact fun z hz => treeGram_all _ _ n (hcut.full z hz)
  · intro z i j hij
    rw [screens, treeGram_entry _ _ (Nat.zero_le n) i j, hcut.start]
    exact fun k _ => by simp [tagAt, hij]
  · exact fun z => treeGram_nonneg _ _ _ (hcut.terminal z) (hcut.nested z)
  · exact fun i j hij => one_pair hb hH hc hr ht i j (ne_of_apply_ne m hij) hij
      (hwid i j) (hres i j) (hcol i j)

theorem sum_weights {D : Type*} [Fintype D] [DecidableEq D]
    (colour : I → D) (s : I → ℝ)
    (h : ∀ d, ∑ i : {i // colour i = d}, s i.val ^ 2 ≤ 8) :
    ∑ i, s i ^ 2 ≤ (Fintype.card D : ℝ) * 8 := by
  have hu := sum_le_sum (s := univ) (fun d _ => h d)
  rw [Fintype.sum_fiberwise colour (fun i => s i ^ 2)] at hu
  simpa using hu

/-- Squared singular mass over a progression or arbitrary representatives
of unit cells, including all multiplicities at the chosen frequencies. -/
theorem spectral_list
    {w : X → ℝ} {v : Y → ℝ} {P : I → X × Y → ℂ} {V : X × Y → ℂ}
    {p : X × Y → ℕ → ℝ} {r : I → ℝ} {m : I → ℕ}
    {b n L H T : ℕ} {s : I → ℝ} {u : ℝ}
    (hb : 0 < b) (hH : 0 < H) (hL : 0 < L)
    (hc : ∀ i, m i < b^n) (hd : ∀ i, m i < T*H)
    (hr : ∀ i, UnitCell (m i) (r i))
    (hw : ∀ x, 0 ≤ w x) (hm : ∑ x, w x ≤ 1)
    (hv : ∀ y, 0 ≤ v y) (hn : ∑ y, v y ≤ 1)
    (hP : ∀ i z, ‖P i z‖ = 1) (heq : ∀ i j, m i = m j → P i = P j)
    (hV : ∀ z, ‖V z‖ ≤ 1)
    (hcut : Cutoffs V p n)
    (hs : ∀ i, 0 ≤ s i) (hu : 0 ≤ u) (ha : ∀ i, 8 * u ≤ s i ^ 2)
    (ht : LocalTests w v P p r b n L H u)
    (f : I → X → ℂ) (g : I → Y → ℂ)
    (hf : ∀ i, energy w (f i) ≤ 1) (hg : ∀ i, energy v (g i) ≤ 1)
    (ho : orthogonalOn w m f)
    (h : ∀ i, s i ≤ ∑ z, product w v z * (test P f g i z * V z).re) :
    ∑ i, s i ^ 2 ≤ T * (L * (3 : ℝ) ^ n) * 8 := by
  let D := Fin T × Fin L × (Fin n → Fin 3)
  let colour : I → D := fun i =>
    (⟨m i / H, (Nat.div_lt_iff_lt_mul hH).mpr (hd i)⟩,
     ⟨m i % L, Nat.mod_lt _ hL⟩,
     fun k => ⟨tagAt m b k.val i % 3, Nat.mod_lt _ (by norm_num)⟩)
  have hD : (Fintype.card D : ℝ) = T * (L * (3 : ℝ)^n) := by
    simp [D]
  rw [← hD]
  apply sum_weights colour s
  intro d
  let J := {i // colour i = d}
  let e : J → I := Subtype.val
  have he : Function.Injective e := Subtype.val_injective
  have hcol (i j : J) : colour i.val = colour j.val := i.property.trans j.property.symm
  have hl : LocalTests w v (P ∘ e) p (r ∘ e) b n L H u := by
    intro i j hij
    exact ht (e i) (e j) (he.ne hij)
  refine absorb_excess (s := s ∘ e) (u := u) (fun i => ha (e i)) ?_
  refine tree_excess (m := m ∘ e) hb hH (fun i => hc (e i)) (fun i => hr (e i))
    ?_ ?_ ?_ hw hm hv hn (fun i => hP (e i)) (fun i j => heq (e i) (e j)) hV hcut
    (fun i => hs (e i)) hu hl (f ∘ e) (g ∘ e) (fun i => hf (e i)) (fun i => hg (e i))
    (fun i j hij hne => ho (e i) (e j) hij (he.ne hne)) (fun i => h (e i))
  · intro i j
    exact congrArg (fun a : D => a.1.val) (hcol i j)
  · intro i j
    exact congrArg (fun a : D => a.2.1.val) (hcol i j)
  · intro i j k hk
    exact congrArg (fun a : D => (a.2.2 ⟨k, hk⟩).val) (hcol i j)
end CircleLists
