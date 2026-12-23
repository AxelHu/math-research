import CutOverlaps.PlaceSelectActionSphere

noncomputable section
open Set Filter Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect

open scoped ComplexConjugate Pointwise
namespace Projective

open History History.Sets RealMultipliers Topology

variable {A : Type*} {Ω K : Set ℂ} {f : A → ℂ → ℂ} {F : OpenFamily Ω f}
    {x y : ℂ} {M N : Mat} {a b : Function.End Ω} {G : Finset Mat} {n : ℕ}

theorem Match.letter [Fintype A] (q : Match G (letters F)) (i : A) :
    ∃ M ∈ G, M.det = 1 ∧ ∀ z ∈ Ω, Sends M z (f i z) := by
  have hi : domainLetter F i ∈ letters F := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  obtain ⟨M,m,l⟩ := q.2 _ hi
  exact ⟨M,m,l.one,fun z hz => l.sends ⟨z,hz⟩⟩

/-- The finite common pole cannot lie in the domain. Moving it to
infinity needs only a reciprocal coordinate, holomorphic on all of Ω. -/
theorem Match.affine [Fintype A] (q : Match G (letters F)) (bad : ¬ Irreducible G) :
    AffineCoordinate Ω f := by
  have det : ∀ M ∈ G, M.det = 1 := by
    intro M m
    obtain ⟨a,_,l⟩ := q.1 M m
    exact l.one
  rcases sphere det bad with p|⟨c,p⟩
  · refine ⟨id,analyticOnNhd_id,injOn_id Ω,?_⟩
    intro i
    obtain ⟨M,m,_,s⟩ := q.letter i
    refine ⟨M 0 0/M 1 1,M 0 1/M 1 1,?_⟩
    intro z hz
    rw [id_eq,id_eq,← (s z hz).point]
    simp only [num,den,p M m,zero_mul,zero_add,add_div,div_mul_eq_mul_div]
  have off : ∀ x ∈ Ω, x ≠ c := by
    rintro _ h rfl
    obtain ⟨i,hi⟩ := F.moves _ h
    obtain ⟨M,m,_,s⟩ := q.letter i
    exact hi ((s _ h).unique (p M m))
  refine ⟨fun x => (x-c)⁻¹,?_,?_,?_⟩
  · intro x hx
    exact (analyticAt_id.sub analyticAt_const).inv (sub_ne_zero.mpr (off _ hx))
  · exact fun _ _ _ _ e => sub_left_inj.mp (inv_injective e)
  intro i
  obtain ⟨M,m,one,s⟩ := q.letter i
  exact ⟨den M c^2,M 1 0 * den M c,fun x hx =>
    invert_point one (p _ m) (s _ hx) (off x hx) (off _ ((F.letter i).maps hx))⟩

end Projective

end CutOverlaps.PlaceSelect
