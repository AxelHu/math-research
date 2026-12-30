module
public import CommutingLifts.ChromaticSliceBinary

/-!
# The full higher cokernel at even m greater than four
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace ChromaticSlice

open Finset
open scoped Classical

variable {V P : Type*} [Fintype V] [LinearOrder V] [AddCommGroup P]
variable {N r : ℕ} {u : V → V → (V → ℕ) → P}
variable {G : Graph V}

variable {y : ℕ}

/-- Four-cliques of the given graph. -/
abbrev Quad (G : Graph V) := {s : Finset V // #s = 4 ∧ Complete G s}

theorem generator_exists (N y : ℕ) (s : Quad G) :
    ∃ w : Coker G N 1, ∃ i j k l : V,
      Distinct4 i j k l ∧ ({i,j,k,l} : Finset V) = s.val ∧
      middle (cls G N 1) y i j k l = w := by
  obtain ⟨i,j,k,l,hij,hik,hil,hjk,hjl,hkl,he⟩ := card_eq_four.mp s.property.1
  exact ⟨_,i,j,k,l,⟨hij,hik,hil,hjk,hjl,hkl⟩,he.symm,rfl⟩

def generator (N y : ℕ) (s : Quad G) : Coker G N 1 :=
  (generator_exists N y s).choose

theorem generator_spec (N y : ℕ) (s : Quad G) :
    ∃ i j k l : V, Distinct4 i j k l ∧ ({i,j,k,l} : Finset V) = s.val ∧
      middle (cls G N 1) y i j k l = generator N y s :=
  (generator_exists N y s).choose_spec

theorem generator_double (hN : N = 2*y+2) (s : Quad G) :
    generator N y s + generator N y s = 0 := by
  obtain ⟨i,j,k,l,h,_,he⟩ := generator_spec N y s
  rw [← he]
  exact (cls_relations G N 1).middle_double h hN

theorem generator_ext (hy : 0<y) (hN : N = 2*y+2) (f : Coker G N 1 →ₗ[ℤ] P)
    (hf : ∀ s : Quad G, f (generator N y s) = 0) : f = 0 := by
  have hm : NoMiddle (fun i j a ↦ f (cls G N 1 i j a)) N := by
    intro i j k l y' h4 _ hy'
    have : y' = y := by omega
    subst y'
    change f (middle (cls G N 1) y i j k l) = 0
    by_cases hp : middle (cls G N 1) y i j k l = 0
    · rw [hp, map_zero]
    let s : Quad G := ⟨{i,j,k,l}, h4.card, middle_complete (descends_mkQ G N 1) h4 hy hN hp⟩
    obtain ⟨a,b,c,d,hd,hs,he⟩ := generator_spec N y s
    rw [(cls_relations G N 1).middle_eq h4 hy hN hd hs.symm, he, hf]
  exact coker_ext_zero f fun e ↦ (post_relations f).zero_of_noMiddle hm (by omega)
    e.ordered.ne e.left e.right e.weight

/-- The map is canonical. Only its inverse uses a choice of an ordering,
and all such orderings give the same class. -/
def coordinates (G : Graph V) (hn : N%2=0) : Coker G N 1 →ₗ[ℤ] (Quad G → ZMod 2) :=
  LinearMap.pi fun s ↦ (quadTest_descends (p := (1 : ZMod 2)) (by decide)
    hn s.property.1 s.property.2).onCoker

theorem generator_coordinate (hy : 0<y) (hN : N = 2*y+2) (hn : N%2=0) (s : Quad G) :
    coordinates G hn (generator N y s) = Pi.single s 1 := by
  obtain ⟨i,j,k,l,h,hs,he⟩ := generator_spec N y s
  funext t
  have hg : G (min i j) (max i j) := s.property.2.pair (by rw [← hs]; simp)
    (by rw [← hs]; simp) h.ij
  rw [← he, middle, four, add_comm (dot l y), coordinates, LinearMap.pi_apply,
    Descends.onCoker_cls, quad_probe t.property.1 h.ij h.ik h.il h.jk h.jl h.kl hg
    (by omega) hy (by omega), two_smul_odd (p := (1 : ZMod 2)) (by decide) (by omega),
    Pi.single_apply]
  simp [hs, Subtype.val_inj, eq_comm]

/-- Explicit integral cokernel computation for every graph at even
`m = N+2 ≥ 6`, including graphs without any four-clique. -/
def higherEquiv (G : Graph V) (hN : 4 ≤ N) (hn : N%2=0) :
    Coker G N 1 ≃+ (Quad G → ZMod 2) :=
  let y := N/2-1
  have hy : 0<y := by unfold y; omega
  have he : N=2*y+2 := by unfold y; omega
  binaryEquiv (generator N y) (generator_double he) (coordinates G hn)
    (fun s ↦ by
      rw [generator_coordinate hy he hn]
      funext t
      simp only [Pi.single_apply]
      split <;> simp_all) (generator_ext hy he)

end ChromaticSlice

end
end CommutingLifts
