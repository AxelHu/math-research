module
public import CommutingLifts.CommutingLeavesProjectors
public import CommutingLifts.CommutingLeavesPresentation

/-!
# The unique residue face and the shift in adjoint degree
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace CommutingLeaves

open Finset
open scoped Classical

namespace Lattice

variable {R G : Type} [CommRing R] [Group G]
variable {A B C D E F : Lattice R G}

/-- Summing all the coordinate projections for every choice of root
of one colour gives one copy of the block for each such root. -/
structure RootProjections (f : Lin A A) (n : ℕ) where
  ι : Type
  [finite : Fintype ι]
  [action : MulAction G ι]
  free (g : G) (i : ι) : g • i = i → g = 1
  P : ι → Lin A A
  perm (g : G) (i : ι) (x : A.V) : P (g • i) (A.ρ g x) = A.ρ g (P i x)
  recover : ∑ i, P i = n • f

attribute [instance] RootProjections.finite RootProjections.action

variable {ι : Type} [DecidableEq ι]

def unused (wt : ι → ℕ) (e : Finset ι) (v : ι) :=
  wt v - if v ∈ e then 1 else 0

structure Colours (A : Lattice R G) (wt : ι → ℕ) (j : ℕ) where
  faces : Finset (Finset ι)
  size (e) : e ∈ faces → e.card = j
  pos (e) : e ∈ faces → ∀ v ∈ e, 0 < wt v
  block : Finset ι → Lin A A
  total : ∑ e ∈ faces, block e = LinearMap.id
  rooted (e) : e ∈ faces → ∀ v, RootProjections (block e) (unused wt e v)

variable {p : ℕ} {wt : ι → ℕ} [Fintype ι]

def residue (p : ℕ) (wt : ι → ℕ) := univ.filter (fun v => wt v % p = 1)

lemma residue_unique (hp : 1 < p) {e : Finset ι}
    (he : ∀ v ∈ e, 0 < wt v) (hd : ∀ v, p ∣ unused wt e v) :
    e = residue p wt := by
  ext v
  simp only [residue, mem_filter, mem_univ, true_and]
  specialize hd v
  by_cases h : v ∈ e
  · simp only [unused, h, ite_true] at hd
    obtain ⟨k,hk⟩ := hd
    have eq : wt v = 1+p*k := by have := he v h; omega
    rw [eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp]
    simp [h]
  · simp only [unused, h, ite_false, Nat.sub_zero] at hd
    simp [h, Nat.mod_eq_zero_of_dvd hd]

variable [Fintype G] {j : ℕ}

theorem Colours.weak_off (c : Colours A wt j) (hp : 1 < p)
    (hu : ∀ n : ℕ, ¬p ∣ n → IsUnit (n : R))
    (he : residue p wt ∉ c.faces) : A.Weak := by
  unfold Weak
  rw [← c.total]
  refine null_sum _ _ fun e h => ?_
  have hx : ¬∀ v, p ∣ unused wt e v := fun hd => he (residue_unique hp (c.pos e h) hd ▸ h)
  push Not at hx
  obtain ⟨v,hv⟩ := hx
  let b := c.rooted e h v
  apply null_of_multiple (hu _ hv)
  rw [← b.recover]
  exact free_sum b.P b.free b.perm

theorem Colours.weak_degree (c : Colours A wt j) (hp : 1 < p)
    (hu : ∀ n : ℕ, ¬p ∣ n → IsUnit (n : R))
    (he : j ≠ (residue p wt).card) : A.Weak :=
  c.weak_off hp hu (fun h => he (c.size _ h).symm)

variable [IsDomain R] [CharZero R] {Z : Lattice R G}

theorem graph_shift (t : Tail R G) (a : Boundary (t.T 0) (t.B 0) Z)
    (hn : Function.Surjective (t.T 0).norm) (hb : t.Bounded)
    (hc : ∀ i, Colours (t.T i) wt (j+1+i))
    (hp : 1 < p) (hu : ∀ n : ℕ, ¬p ∣ n → IsUnit (n : R))
    (q : ℕ) (he : (residue p wt).card = j+1+q) :
    Nonempty (Submodule.torsion R a.H ≃ₗ[R] (t.T q).tate q) := by
  apply exceptional_torsion t a hn hb q
  intro i hi
  exact (hc i).weak_degree hp hu (by omega)

theorem graph_vanish (t : Tail R G) (a : Boundary (t.T 0) (t.B 0) Z)
    (hb : t.Bounded) (hc : ∀ i, Colours (t.T i) wt (j+1+i))
    (hp : 1 < p) (hu : ∀ n : ℕ, ¬p ∣ n → IsUnit (n : R))
    (he : ∀ i, residue p wt ∉ (hc i).faces) :
    Subsingleton (Submodule.torsion R a.H) :=
  no_torsion t a hb (fun i => (hc i).weak_off hp hu (he i))

end Lattice

end CommutingLeaves

end
end CommutingLifts
