module
public import CommutingLifts.SelectionTable
public import CommutingLifts.SelectionCount

/-!
# Integer coefficient coordinates and equality of the two cardinalities
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Plane
open Finset MvPolynomial

variable {n l d e : ℕ}

variable {R : Type*} [CommRing R]

def finish (n e g : ℕ) : Finset (YExp n) :=
  if g ≤ e then (compositions n (e-g)).map Finsupp.equivFunOnFinite.symm.toEmbedding else ∅

@[simp] theorem mem_finish {m : YExp n} {g : ℕ} :
    m ∈ finish n e g ↔ g + Finsupp.degree m = e := by
  rw [finish, Finsupp.degree_eq_sum]
  split
  next h =>
    rw [mem_map]
    constructor
    · rintro ⟨a, ha, rfl⟩
      have hu := mem_compositions.mp ha
      change g + weight a = e
      omega
    · intro hm
      exact ⟨(m : Fin n → ℕ), mem_compositions.mpr (by unfold weight; omega),
        Finsupp.equivFunOnFinite.symm_apply_apply m⟩
  next h => simp; omega

abbrev Probe (n l d e : ℕ) :=
  Σ x : ↥(compositions n d), Σ w : Word n l, ↥(finish n e (score x w))

abbrev Candidate (n l d e : ℕ) :=
  Σ t : ↥(range (d+1)), Σ x : ↥(compositions n t), Σ w : Word n l,
    Σ k : ↥(range (zerosAt x w).card), ↥(finish n e (score x w + k))

theorem card_probe (n l d e : ℕ) :
    Fintype.card (Probe n l d e) = inventory n l d (fun g => (finish n e g).card) := by
  simp only [Probe, Fintype.card_sigma, Fintype.card_coe, inventory]
  exact Finset.sum_attach (compositions n d) (fun x => ∑ w : Word n l, (finish n e (score x w)).card)

theorem card_candidate (n l d e : ℕ) :
    Fintype.card (Candidate n l d e) = Fintype.card (Probe n (l+1) d e) := by
  rw [card_probe, inventory_next]
  simp only [Candidate, Fintype.card_sigma, Fintype.card_coe, budget]
  rw [← Finset.sum_attach (range (d+1))]
  apply sum_congr rfl
  intro t _
  rw [← Finset.sum_attach (compositions n t.val)]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro w _
  exact Finset.sum_attach _ (fun k => (finish n e (score x.val w + k)).card)

def probe (T : Table n l R) (p : Probe n l d e) : R :=
  (T p.1.val p.2.1).coeff (root p.1.val p.2.1 + p.2.2.val)

theorem table_peak {T : Table n l R} (hg : Graded d e T) (ht : T ≠ 0) :
    ∃ x w, T x w ≠ 0 ∧ EarlierZero T x w := by
  classical
  let s := ((compositions n d) ×ˢ (univ : Finset (Word n l))).filter
    fun p => T p.1 p.2 ≠ 0
  have hu : s.Nonempty := by
    by_contra h
    apply ht
    funext x w
    by_contra hne
    have hx : weight x = d := Classical.byContradiction fun h => hne (hg.vanish _ _ h)
    exact h ⟨(x,w), mem_filter.mpr ⟨mem_product.mpr ⟨mem_compositions.mpr hx, mem_univ _⟩, hne⟩⟩
  obtain ⟨⟨x,w⟩, hx, hm⟩ := exists_max_image s (fun p => level p.1 p.2) hu
  refine ⟨x,w,(mem_filter.mp hx).2, ?_⟩
  intro y v h
  by_contra hy
  have hd : weight y = d := Classical.byContradiction fun h => hy (hg.vanish _ _ h)
  exact h.not_ge (hm (y,v) (mem_filter.mpr
    ⟨mem_product.mpr ⟨mem_compositions.mpr hd,mem_univ _⟩, hy⟩))

theorem probes_injective [IsDomain R] {T : Table n l R} (hg : Graded d e T)
    (hc : Compatible d T) (hp : ∀ p : Probe n l d e, probe T p = 0) : T = 0 := by
  by_contra ht
  obtain ⟨x,w,hu,hz⟩ := table_peak hg ht
  obtain ⟨m,hm,hn⟩ := leading_probe hg hc hz hu
  have hx : weight x = d := Classical.byContradiction fun h => hu (hg.vanish _ _ h)
  exact hn (hp ⟨⟨x,mem_compositions.mpr hx⟩,w,⟨m,mem_finish.mpr hm⟩⟩)

end Plane

end
end CommutingLifts
