module
public import CommutingLifts.CumulantsExtend
public import CommutingLifts.CumulantsEuler

/-!
# The cochain theorem for a skew tuple, with every projection field discharged
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants
namespace Grid
open ColorTable

variable {V C T : Type*} [LinearOrder V] [LinearOrder C] [LinearOrder T] (g : Grid V C T)

open Equiv Finset MvPolynomial
open scoped Classical

variable {L K : Type*} [CommRing K] (A : Stock V L)

variable [Fintype V] [Fintype C]

variable [LinearOrder L] [IsDomain K] [UniqueFactorizationMonoid K]

open Restrictions PairTable Elimination
variable [Fintype L] [Fintype T] {s : ℕ}

abbrev Tableau := {w : A.Word // g.Valid (A.read w)}

abbrev Source (K : Type*) [CommRing K] := ↥(A.space K (g.graph ⊥))

def substitute (K : Type*) [CommRing K] :
    MvPolynomial V K →+* MvPolynomial T K :=
  ((g.diagram K).comp (g.column K)).toRingHom

def onRows (K : Type*) [CommRing K] [IsDomain K] [UniqueFactorizationMonoid K] :
    g.Source A K →ₛₗ[g.substitute K] (g.Tableau A → MvPolynomial T K) where
  toFun v i := g.project A v.val i.val
  map_add' u v := by
    funext i
    exact g.additive A u.property v.property _
  map_smul' r v := by
    funext i
    exact g.semilinear A v.property i.val r

def tableData (c : T → Clr s) (b : Pairs T → ℕ) (hb : ∀ t, b t ≤ g.minimum t) :
    Counts (g.Tableau A) T s where
  col := c
  shift := b
  inv i := g.inv (A.read i.val)
  small i t := (hb t).trans (g.lower i.property.vert t)

def inside (K : Type*) [CommRing K] (B : Setoid T) :
    Submodule (MvPolynomial V K) (g.Source A K) :=
  (A.space K (g.graph B)).comap (A.space K (g.graph ⊥)).subtype

omit [Fintype V] [Fintype C] [Fintype L] [Fintype T] [LinearOrder L]
    [IsDomain K] [UniqueFactorizationMonoid K] in
theorem forget {D B : Setoid T} (h : B ≤ D) {f : A.Word → MvPolynomial V K}
    (hf : A.Spl (g.graph D) f) : A.Spl (g.graph B) f :=
  fun i j hij => hf i j (g.graph_mono h hij)

def basisLift (K : Type*) [CommRing K] [IsDomain K] [UniqueFactorizationMonoid K]
    (B : Setoid T) (w : A.Word) : g.Source A K :=
  ⟨fun y => scalar K ((g.gradedGenerators (K := ℤ) A B w).choose y),
    g.forget A bot_le
      (g.extend_generator A K (g.gradedGenerators (K := ℤ) A B w).choose_spec.1).spline⟩

omit [Fintype T] in
theorem basisSpec (B : Setoid T) (w : A.Word) :
    g.Generator A B w (g.basisLift A K B w).val :=
  g.extend_generator A K (g.gradedGenerators (K := ℤ) A B w).choose_spec.1

omit [Fintype T] in
theorem basisUniform (B : Setoid T) (w : g.Tableau A) :
    Uniform (g.basisLift A K B w.val).val := by
  obtain ⟨m,hm⟩ := (g.gradedGenerators (K := ℤ) A B w.val).choose_spec.2 w.property
  exact ⟨m,fun y => (hm y).map (Int.castRingHom K)⟩

variable (c : T → Clr s) (b : Pairs T → ℕ) (hb : ∀ t, b t ≤ g.minimum t)

/-- Every field is constructed from the tuple, stock, colors and allowed
shifts. In particular no spline-lifting or projection oracle is assumed. -/
def actual (K : Type*) [CommRing K] [IsDomain K] [UniqueFactorizationMonoid K] :
    Projection ((g.tableData A c b hb).edges K)
      (MvPolynomial V K) (g.Source A K) A.Word where
  X := (A.space K (g.graph ⊥)).subtype
  sep := Submodule.subtype_injective _
  φ := g.substitute K
  Ψ := g.onRows A K
  keep := Subtype.val
  mono := fun _ _ h => h
  L π := g.inside A K (Setoid.comap c π)
  res π σ h := by
    intro f hf
    exact g.forget A (D := Setoid.comap c π) (B := Setoid.comap c σ)
      (fun _ _ h' => h h') hf
  G π := g.basisLift A K (Setoid.comap c π)
  inside π w := (g.basisSpec (K := K) A (Setoid.comap c π) w).spline
  early π w := (g.basisSpec (K := K) A (Setoid.comap c π) w).early
  lead π w v hv he := by
    change (g.basisLift A K (Setoid.comap c π) w).val w ∣ v.val w
    rw [(g.basisSpec A _ w).lead]
    exact g.necessary A (B := Setoid.comap c π) w hv he
  bad π w hn := by
    funext i
    exact (g.basisSpec (K := K) A (Setoid.comap c π) w).bad
      (fun h => hn ⟨⟨w,h⟩,rfl⟩) i.val
  initial v i h := g.initial A i.property h
  value π i := g.evaluated A (g.basisSpec (K := K) A (Setoid.comap c π) i.val) i.property
  content π v hv i := g.shift_divides A (B := Setoid.comap c π) (f := v.val) hv i.val hb

def system (K : Type*) [CommRing K] [IsDomain K] [UniqueFactorizationMonoid K] :
    System K s (g.Tableau A) :=
  (g.tableData A c b hb).family (g.actual A c b hb K).rows

theorem skew_exact (i : ℕ) (hi : i ≠ s)
    (v : (g.system A c b hb K).diagram.Vec (i+1))
    (hv : (g.system A c b hb K).diagram.boundary (i+1) v = 0) :
    ∃ u, v = (g.system A c b hb K).diagram.boundary i u :=
  (g.system A c b hb K).outside_top i hi v hv

end Grid

end Cumulants

end
end CommutingLifts
