module
public import PriceParity.Structural

@[expose] public section

/-!
# Constrained counts of transfers

Fix any probe phase q. Count pairs of linear maps into and out of a
target satisfying the transfer identity and having central image.
A defect test asks either for one nonzero vector in the kernel of the
first map, or for the range of the second map to lie in a fixed proper
subspace. Any collection of such constraints may be imposed.
-/

namespace PhasePrices.Parity

noncomputable section
open Finset Module Submodule

universe u

variable {K : Type u} {I J : Type*} [Field K] [Fintype I] [Fintype J] [Nonempty J]
    {U X Y Z : Type u} [AddCommGroup U] [Module K U]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [AddCommGroup Z] [Module K Z] {L : J → I → K}

abbrev Defect (q : Code K I) :=
  {v : q.space // v ≠ 0} ⊕ {P : Submodule K q.space // P ≠ ⊤}

instance defectFinite (q : Code K I) : Finite (Defect q) := by
  have : Finite (Submodule K q.space) :=
    Finite.of_injective (fun P => (P : Set q.space)) SetLike.coe_injective
  unfold Defect
  infer_instance

structure Probe (L : J → I → K) (q a : Code K I) where
  into : q.space →ₗ[K] a.space
  back : a.space →ₗ[K] q.space
  small : Small L a.phase into
  tr : Transfer L q.phase a.phase into back

variable {q a b c : Code K I}

@[ext] lemma Probe.ext {p r : Probe L q a} (h : p.into = r.into) (k : p.back = r.back) :
    p = r := by cases p; cases r; congr

instance probeFinite (L : J → I → K) (q a : Code K I) : Finite (Probe L q a) :=
  Finite.of_injective (fun p => ((⇑p.into,⇑p.back) : (q.space → a.space) × (a.space → q.space)))
    (fun _ _ h => Probe.ext (LinearMap.ext (congrFun (congrArg Prod.fst h)))
      (LinearMap.ext (congrFun (congrArg Prod.snd h))))

def Probe.has (p : Probe L q a) : Defect q → Prop
  | .inl v => p.into v.val = 0
  | .inr U => ∀ x, p.back x ∈ U.val

def probes (L : J → I → K) (q a : Code K I) (s : Set (Defect q)) :=
  Nat.card {p : Probe L q a // ∀ d ∈ s, p.has d}

lemma probes_pos (L : J → I → K) (q a : Code K I) (s : Set (Defect q)) :
    0 < probes L q a s := by
  let z : Probe L q a :=
    ⟨0,0,⟨fun x => by rw [post_zero]; exact central_zero _⟩,
      ⟨fun x y => by rw [post_zero,post_zero,polar_zero,polar_zero_right]⟩⟩
  have hz : ∀ d ∈ s, z.has d := by
    rintro (v|P) _
    · rfl
    exact fun _ => P.val.zero_mem
  have : Nonempty {p : Probe L q a // ∀ d ∈ s, p.has d} := ⟨⟨z,hz⟩⟩
  exact Nat.card_pos

def Probe.send (p : Probe L q a) (e : a.space →ₗ[K] b.space)
    (d : b.space →ₗ[K] a.space) {t : I → b.space}
    (h : Transfer L a.phase (translate b.phase t) e d) : Probe L q b := by
  have ht := p.tr.comp h
  have hs := ht.symm.small_other ((p.tr.small_other p.small).comp d)
  exact ⟨_,_,hs.unshift,ht.unshift hs.unshift⟩

def Probe.pullback (p : Probe L q b) (e : a.space →ₗ[K] b.space)
    (d : b.space →ₗ[K] a.space) {t : I → b.space}
    (h : Transfer L a.phase (translate b.phase t) e d) : Probe L q a := by
  have hs := p.small.shift t
  have ht : Transfer L q.phase (translate b.phase t) p.into p.back := by
    constructor
    intro W _ _ x y
    exact ((p.small.act x).translate y t).trans (p.tr.act x y)
  have hr := ht.comp h.symm
  exact ⟨_,_,hr.symm.small_other ((ht.small_other hs).comp e),hr⟩


end
end PhasePrices.Parity
