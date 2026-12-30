module
public import CommutingLifts.BalancedFusionStrip

/-!
# The largest word after alternating columns and new letters
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace BalancedFusion

open Finset Module Cumulants
open scoped Classical

open ColorTable Equiv
variable {V C T L : Type*} [LinearOrder V] [LinearOrder C] [LinearOrder T]
  [LinearOrder L] {g : Grid V C T} {p : Pairs T} {S : Finset V}

/-- Renaming new letters. With a fixed standard extension this is the
same as permuting their positions before the column action. -/
def Fresh (S : Finset V) (ρ : Perm V) := ∀ j, j ∉ S → ρ j = j

namespace Strip

theorem column_before {u v : V} (hc : g.col v = g.col u) (hv : u < v) :
    g.row v < g.row u := by
  have h := (g.order _ _).mp hv
  rw [hc] at h
  rcases h with h|h
  · omega
  exact (lt_irrefl _ h.2).elim

variable [Fintype V]

omit [Fintype V] in
theorem perm_closed (τ : Perm V) (R : Finset V) (h : ∀ j ∈ R, τ j ∈ R)
    (i : V) (hi : τ i ∈ R) : i ∈ R := by
  have he : R.image τ = R :=
    eq_of_subset_of_card_le (image_subset_iff.mpr h) (by rw [card_image_of_injective _ τ.injective])
  obtain ⟨j,hj,hij⟩ := mem_image.mp (he.symm ▸ hi : τ i ∈ R.image τ)
  exact τ.injective hij ▸ hj

variable {A : Stock V L} {w : A.Word} {ρ τ : Perm V}

theorem preserves (h : Strip g p S) (hr : Fresh S ρ)
    (hc : τ ∈ g.group) (i : V) (hi : i ∉ S)
    (hf : ∀ j, j < i → (ρ * τ) j = j) : τ i ∉ S := by
  intro he
  have back (j : V) (hj : g.col j = g.col i) (hs : j ∈ S) : j < i := by
    rcases lt_trichotomy i j with hij|hij|hij
    · exact (hi (h.upper _ hs _ hj.symm (column_before hj hij))).elim
    · exact (hi (hij.symm ▸ hs)).elim
    · exact hij
  let R := univ.filter (fun j => g.col j = g.col i ∧ j < i)
  have hs (j : V) (hj : j ∈ R) : τ j ∈ R := by
    obtain ⟨_,e,a⟩ := mem_filter.mp hj
    have b := ((g.member τ).mp hc j).trans e
    refine mem_filter.mpr ⟨mem_univ _,b,?_⟩
    by_cases hx : τ j ∈ S
    · exact back _ b hx
    have ht := hf j a
    rw [Perm.mul_apply,hr _ hx] at ht
    rwa [ht]
  have e := (g.member τ).mp hc i
  exact lt_irrefl i (mem_filter.mp (perm_closed τ R hs i
    (mem_filter.mpr ⟨mem_univ _,e,back _ e he⟩))).2.2

theorem orbit (h : Strip g p S) (hw : Largest S (A.read w))
    (ht : g.Valid (A.read w)) (hr : Fresh S ρ)
    (hc : τ ∈ g.group) (hn : ρ * τ ≠ 1) :
    A.act w (ρ * τ) < w := by
  let R := Finset.univ.filter (fun i => (ρ * τ) i ≠ i)
  have hs : R.Nonempty := by
    by_contra h
    apply hn
    ext i
    by_contra hne
    exact h ⟨i,mem_filter.mpr ⟨mem_univ _,hne⟩⟩
  let i := R.min' hs
  have hi : (ρ * τ) i ≠ i := (mem_filter.mp (R.min'_mem hs)).2
  have fixed (j : V) (hj : j < i) : (ρ * τ) j = j := by
    by_contra hne
    exact (not_le.mpr hj) (R.min'_le j (mem_filter.mpr ⟨mem_univ _,hne⟩))
  have hlt : i < (ρ * τ) i := lt_of_le_of_ne (le_of_not_gt
    (fun a => hi ((ρ * τ).injective (fixed _ a)))) hi.symm
  apply A.before i
  · intro j hj
    rw [A.read_act, fixed _ hj]
  rw [A.read_act]
  by_cases hv : i ∈ S
  · by_cases hm : (ρ * τ) i ∈ S
    · exact hw.desc i hv _ hm hlt
    exact hw.big i hv _ hm
  have ha : (ρ * τ) i = τ i := hr _ (h.preserves hr hc i hv fixed)
  rw [ha] at hlt ⊢
  have hb := (g.member τ).mp hc i
  exact g.climb ht hb (column_before hb hlt)

end Strip

end BalancedFusion

end
end CommutingLifts
