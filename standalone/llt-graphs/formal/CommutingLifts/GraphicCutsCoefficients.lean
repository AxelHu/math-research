module
public import CommutingLifts.GraphicCutsSpan

/-!
# Triangular coefficient functionals and linear independence over the coefficient ring
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace GraphicCuts

open Finset
open scoped Classical

namespace Shift
open MvPolynomial

variable {K : Type*} [CommRing K]

def step (K I : Type*) [CommRing K] (k : ℕ) : Forms (Option I) K →ₗ[K] Forms I K where
  toFun f := (optionEquivLeft K I f).coeff k
  map_add' := by simp
  map_smul' := by
    intro a f
    simp [smul_eq_C_mul, Polynomial.coeff_C_mul]

def pick (K : Type*) [CommRing K] : (n : ℕ) → Orders n → (Form n K →ₗ[K] K)
  | 0, _ => (isEmptyAlgEquiv K Empty).toLinearEquiv.toLinearMap
  | n+1, u => (pick K n u.2).comp (step K (Coordinates n) u.1)

theorem step_low {I : Type*} {a b : ℕ} (f : Forms (Option I) K) (h : a < b) :
    step K I a (X none ^ b * f) = 0 := by
  change (optionEquivLeft K I _).coeff _ = 0
  simp [Polynomial.coeff_X_pow_mul', h.not_ge]

theorem step_same {I : Type*} (f : Forms (Option I) K) (a : ℕ) :
    step K I a (X none ^ a * f) = restrict K I f := by
  change (optionEquivLeft K I _).coeff _ = _
  simp [Polynomial.coeff_X_pow_mul', const_coeff]

def Before : (n : ℕ) → Orders n → Orders n → Prop
  | 0, _, _ => True
  | n+1, u, v => u.1 < v.1 ∨ u.1 = v.1 ∧ Before n u.2 v.2

theorem first_pick (n : ℕ) (u v : Orders n) (f : Form n K) (h : First n v f)
    (hu : Before n u v) : pick K n u f = if u = v then 1 else 0 := by
  induction n with
  | zero =>
    change f = 1 at h
    cases u
    cases v
    simp [h, pick]
  | succ n ih =>
    obtain ⟨g,rfl,hg⟩ := h
    rw [pick, LinearMap.comp_apply]
    rcases hu with hl | ⟨he,ht⟩
    · rw [step_low _ hl, map_zero, ite_eq_right]
      intro e
      exact hl.ne (congrArg Prod.fst e)
    · rw [he, step_same, ih _ _ _ hg ht]
      have e : u.2 = v.2 ↔ u = v := ⟨fun eq => Prod.ext he eq, fun eq => congrArg Prod.snd eq⟩
      by_cases q : u = v
      · rw [ite_eq_left (e.mpr q), ite_eq_left q]
      · rw [ite_eq_right (mt e.mp q), ite_eq_right q]

theorem earliest {J : Type*} (n : ℕ) (u : J → Orders n) (s : Finset J) (h : s.Nonempty) :
    ∃ i ∈ s, ∀ j ∈ s, Before n (u i) (u j) := by
  induction n generalizing s with
  | zero =>
    obtain ⟨i,hi⟩ := h
    exact ⟨i,hi,fun _ _ => True.intro⟩
  | succ n ih =>
    obtain ⟨p,hp,hmin⟩ := exists_min_image s (fun j => (u j).1) h
    let t := s.filter fun i => (u i).1 = (u p).1
    have ht : t.Nonempty := ⟨p, mem_filter.mpr ⟨hp,rfl⟩⟩
    obtain ⟨i,hi,hj⟩ := ih (fun j => (u j).2) t ht
    obtain ⟨his,hei⟩ := mem_filter.mp hi
    refine ⟨i,his,?_⟩
    intro j hjs
    rcases lt_or_eq_of_le (hmin j hjs) with hl | he
    · exact Or.inl (hei.trans_lt hl)
    · exact Or.inr ⟨hei.trans he,hj j (mem_filter.mpr ⟨hjs,he.symm⟩)⟩

theorem independent (K : Type*) [CommRing K] {n : ℕ} {L : Square (Labels n)}
    (hs : Sym L) : LinearIndependent K (poly K hs) := by
  apply linearIndependent_iff'.mpr
  intro s g eq i hi
  by_contra hn
  let t := s.filter fun j => g j ≠ 0
  have ht : t.Nonempty := ⟨i,mem_filter.mpr ⟨hi,hn⟩⟩
  obtain ⟨p,hp,h⟩ := earliest n (fun j : Index n L => j.val) t ht
  have e := congrArg (pick K n p.val) eq
  rw [map_sum, map_zero, sum_eq_single_of_mem p (mem_filter.mp hp).1] at e
  · rw [map_smul, first_pick _ _ _ _ (poly_spec K hs p).2 (h p hp), ite_eq_left rfl,
      smul_eq_mul,mul_one] at e
    exact (mem_filter.mp hp).2 e
  · intro j hj hne
    by_cases hc : g j = 0
    · simp [hc]
    have he : p.val ≠ j.val := fun e => hne (Subtype.ext e.symm)
    rw [map_smul, first_pick _ _ _ _ (poly_spec K hs j).2 (h j (mem_filter.mpr ⟨hj,hc⟩)),
      ite_eq_right he, smul_zero]

def representative (K : Type*) [CommRing K] {n : ℕ} {L : Square (Labels n)} (hs : Sym L)
    (u : Index n L) : space K n L := ⟨poly K hs u,(poly_spec K hs u).1⟩

theorem full (K : Type*) [CommRing K] [IsDomain K] {n : ℕ} {L : Square (Labels n)}
    (hs : Sym L) :
    ⊤ ≤ Submodule.span K (Set.range (representative K hs)) := by
  intro f _
  have ee : (Submodule.span K (Set.range (representative K hs))).map
      (space K n L).subtype = space K n L := by
    rw [Submodule.map_span, ← Set.range_comp]
    exact span_poly K n L hs
  have hm : (f : Form n K) ∈ (Submodule.span K (Set.range (representative K hs))).map
      (space K n L).subtype := by rw [ee]; exact f.property
  obtain ⟨g,hg,he⟩ := hm
  have eq : g = f := Subtype.ext he
  exact eq ▸ hg

/-- With arbitrary integral capacities, the explicit products of cut
forms on the normal trees are a module basis over any integral domain. -/
def basis (K : Type*) [CommRing K] [IsDomain K] {n : ℕ} {L : Square (Labels n)}
    (hs : Sym L) : Module.Basis (Index n L) K (space K n L) :=
  Module.Basis.mk (v := representative K hs)
    (LinearIndependent.of_comp (space K n L).subtype (independent K hs)) (full K hs)

theorem basis_apply (K : Type*) [CommRing K] [IsDomain K] {n : ℕ} {L : Square (Labels n)}
    (hs : Sym L) (u : Index n L) : (basis K hs u).val = product K n (path (shape hs u)) := by
  rw [basis, Module.Basis.mk_apply]
  rfl

end Shift

end GraphicCuts

end
end CommutingLifts
