module
public import CommutingLifts.GraphicCutsPacking

/-!
# Point count equality exactly when all normal products have a zonotope witness
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace GraphicCuts

open Finset
open scoped Classical

variable {V : Type*}

/-- Choose a deepest branching point, with one of its labels first
and the root unchanged. The branch can consist of coincident labels. -/
theorem deepest [Fintype V] (r : V) {B : Square (Option V)}
    (hb : Tree B) (hr : B (some r) (some r) = 0) :
    ∃ (e : Equiv.Perm (Option V)) (a k : ℕ), e (some r) = some r ∧
      Top (relabel e B) a k ∧ ∀ i j, i ≠ j → rest (relabel e B) i j ≤ a := by
  let S := univ.filter (fun z : Option V × Option V => z.1 ≠ some r ∧ z.1 ≠ z.2)
  have hn : S.Nonempty := ⟨(none,some r), mem_filter.mpr ⟨mem_univ _,by simp⟩⟩
  obtain ⟨⟨v,w⟩,hvw,hmax⟩ := exists_max_image S (fun z => B z.1 z.2) hn
  obtain ⟨hv,hw⟩ := (mem_filter.mp hvw).2
  have m (i j : Option V) (hij : i ≠ j) : B i j ≤ B v w := by
    by_cases h : i = some r
    · subst i
      have := hb.left (some r) j
      omega
    exact hmax (i,j) (mem_filter.mpr ⟨mem_univ _,h,hij⟩)
  let e := Equiv.swap none v
  have he : e none = v := Equiv.swap_apply_left _ _
  refine ⟨e,B v w,B v v - B v w,Equiv.swap_apply_of_ne_of_ne (by simp) (Ne.symm hv),
    ⟨?_,?_,?_⟩,fun i j hij => m _ _ (e.injective.ne (mt Option.some.inj hij))⟩
  · rw [relabel, he]
    exact (Nat.add_sub_of_le (hb.left v w)).symm
  · intro i
    exact m _ _ (e.injective.ne (by simp))
  · obtain ⟨_|i,hi⟩ := e.surjective w
    · exact (hw (he.symm.trans hi)).elim
    · exact ⟨i, by rw [relabel, he, hi]⟩

theorem Packs.of_relabel {d : Bounds V} {B : Square V} (e : Equiv.Perm V)
    (h : Packs (relabel e d) (relabel e B)) : Packs d B := by
  obtain ⟨x,hx⟩ := h
  refine ⟨x ∘ e.symm, ?_⟩
  intro i j
  simpa only [Function.comp_apply, residual, relabel, Equiv.apply_symm_apply] using
    hx (e.symm i) (e.symm j)

theorem Full.packs (n : ℕ) (d : Bounds (Labels n)) (L B : Square (Labels n))
    (h : Full d L) (hb : Canonical n L B) : Packs d B := by
  induction n with
  | zero =>
    refine ⟨fun _ => 0,?_⟩
    rintro ⟨⟩ ⟨⟩
    simp [residual,h.tight.diag]
  | succ n ih =>
    let _ := allLabels n
    let _ : Nonempty (Labels n) := ⟨base n⟩
    obtain ⟨e,a,k,he,g,hm⟩ := deepest (base n) hb.1.toTree hb.2
    have ee : e (base (n+1)) = base (n+1) := he
    have h' := h.change e ee
    have r : Canonical (n+1) (relabel e L) (relabel e B) :=
      (changeNormal e ee L ⟨B,hb⟩).property
    have hf := h'.covers r
    have hnext := h'.next (g.legal r.1.toTree hf)
    apply Packs.of_relabel e
    apply g.pack_up r.1 h'.symm h'.tight h'.dominates hf hm
    exact ih _ _ (rest (relabel e B)) hnext ⟨g.delete r.1 h'.symm, r.2⟩

theorem Packs.directed (n : ℕ) (d : Bounds (Labels n)) (B : Square (Labels n))
    (hd : Tight d) (hb : Tree B) (u : Orders n) (hu : Reads n B u) (hp : Packs d B) :
    Directed n d u := by
  induction n with
  | zero => exact True.intro
  | succ n ih =>
    obtain ⟨⟨a,g⟩,hr⟩ := hu
    have h := g.legal hb (hp.fits hd hb)
    exact ⟨h, ih _ _ (hd.fold h) hb.rest u.2 hr (g.pack_down hb hp)⟩

theorem full_packs {n : ℕ} {d : Bounds (Labels n)} (hd : Tight d) :
    Full d (width d) ↔ ∀ B, Canonical n (width d) B → Packs d B := by
  constructor
  · exact fun h B hb => h.packs _ _ _ B hb
  intro h
  refine ⟨hd,width_sym d,fun _ _ => le_rfl,?_⟩
  intro u hu
  obtain ⟨B,b,r⟩ := exists_normal n _ _ (width_sym d) hu
  exact Packs.directed n d B hd b.toTree u r (h B ⟨b,r.base_zero _ _ _⟩)

/-- Equality of the actual polynomial rank and the pinned point count
at the original scale, including mixed width parities. -/
theorem Shift.rank_iff_packs (K : Type*) [CommRing K] [IsDomain K] [StrongRankCondition K]
    {n : ℕ} {d : Bounds (Labels n)} (hd : Tight d) :
    Module.finrank K (space K n (width d)) = Nat.card {x // Points n d x} ↔
      ∀ B, Canonical n (width d) B → Packs d B := by
  rw [rank K (n := n) (width_sym d), eq_comm,
    ← full_iff hd (width_sym d) (fun _ _ => le_rfl), full_packs hd]

end GraphicCuts

end
end CommutingLifts
