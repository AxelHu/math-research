import PrimeObstruction.IntegralDegrees
import PrimeObstruction.Triple

/-! # Matching data from actual integral Magnus tests on the full permutation table -/

noncomputable section
namespace PrimeObstruction.Integral

open MvPolynomial Finset

abbrev Symbol (σ : Type*) := σ ⊕ σ

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

def permutation (π : Equiv.Perm σ) : Symbol σ → σ := Sum.elim π id

/-- The diagonal specialization of the two copies of the question variables. -/
def inputs (R : Type*) [CommRing R] : Symbol σ → MvPolynomial σ R := Sum.elim X X

def evenDir (R : Type*) [CommRing R] (i : σ) : Symbol σ → MvPolynomial σ R :=
  basis _ (Sum.inl i)

def oddDir (R : Type*) [CommRing R] (i : σ) : Symbol σ → MvPolynomial σ R :=
  basis _ (Sum.inr i)

variable {R : Type*} [CommRing R] {t : ℕ} {l : Signed (Symbol σ)}

omit [Fintype σ] [DecidableEq σ] in
lemma map_inputs (r : MvPolynomial σ R →ₐ[R] MvPolynomial σ R)
    (π : Equiv.Perm σ) (hr : ∀ z, r (X (π z)) = r (X z)) :
    r.toRingHom ∘ inputs R = (r ∘ X) ∘ permutation π := by
  funext i
  cases i with
  | inl x => exact (hr x).symm
  | inr x => rfl

omit [Fintype σ] in
lemma map_dirs (r : MvPolynomial σ R →ₐ[R] MvPolynomial σ R)
    (π : Equiv.Perm σ) (i : σ) :
    r.toRingHom ∘ (evenDir R i + oddDir R (π i)) =
      basis (MvPolynomial σ R) (π i) ∘ permutation π := by
  funext z
  cases z <;> simp [evenDir, oddDir, basis, permutation]

lemma upper_add {ι : Type*} (n : ℕ) (Z U V : ι → R) (w : Signed ι) :
    upper n Z (U+V) w = upper n Z U w + upper n Z V w := by
  induction w with
  | nil => simp [upper]
  | cons i w ih =>
    rcases i with ⟨i,b⟩
    cases b <;> simp only [upper, Pi.add_apply, ih] <;> ring

lemma area_add_right {ι : Type*} (n : ℕ) (Z Y U V : ι → R) (w : Signed ι) :
    area n Z Y (U+V) w = area n Z Y U w + area n Z Y V w := by
  rw [area_skew, area_add, neg_add, ← area_skew, ← area_skew]

def PassesFull (R : Type*) [CommRing R] (d : ℕ) (l : Signed (Symbol σ)) : Prop :=
  ∀ π : Equiv.Perm σ, Through R d (permutation π) l

lemma full_passes (h : PassesFull R (t+1) l) (π : Equiv.Perm σ) :
    Passes (MvPolynomial σ R) (t+1) (permutation π) l :=
  ((h π).map C).passes

lemma graph_upper (h : PassesFull R (t+1) l)
    (r : MvPolynomial σ R →ₐ[R] MvPolynomial σ R) (π : Equiv.Perm σ)
    (hr : ∀ z, r (X (π z)) = r (X z)) (i : σ) :
    r (upper t (inputs R) (evenDir R i) l +
      upper t (inputs R) (oddDir R (π i)) l) = 0 := by
  rw [← upper_add]
  change r.toRingHom _ = 0
  rw [map_upper, map_inputs r π hr, map_dirs]
  exact passes_upper _ l (full_passes h π) _ _

lemma graph_area (h : PassesFull R (t+1) l)
    (r : MvPolynomial σ R →ₐ[R] MvPolynomial σ R) (π : Equiv.Perm σ)
    (hr : ∀ z, r (X (π z)) = r (X z)) (i j : σ) :
    r (area t (inputs R) (evenDir R i) (evenDir R j) l +
      area t (inputs R) (evenDir R i) (oddDir R (π j)) l -
      area t (inputs R) (evenDir R j) (oddDir R (π i)) l +
      area t (inputs R) (oddDir R (π i)) (oddDir R (π j)) l) = 0 := by
  rw [← area_add_right, sub_eq_add_neg,
    ← area_skew t (inputs R) (oddDir R (π i)) (evenDir R j),
    add_assoc, ← area_add_right, ← area_add]
  change r.toRingHom _ = 0
  rw [map_area, map_inputs r π hr, map_dirs, map_dirs]
  exact passes_area _ l (full_passes h π) _ _ _

def matchingData (h : PassesFull R (t+1) l) : MatchingData σ R where
  A i j := area t (inputs R) (evenDir R i) (evenDir R j) l
  D i j := area t (inputs R) (oddDir R i) (oddDir R j) l
  T i j := area t (inputs R) (evenDir R i) (oddDir R j) l
  E i := upper t (inputs R) (evenDir R i) l
  O i := upper t (inputs R) (oddDir R i) l
  diagonal _ := sub_self _
  skew _ _ := area_skew _ _ _ _ _
  graph r π hr := ⟨graph_upper h r π hr, graph_area h r π hr⟩

lemma matching_B (h : PassesFull R (t+1) l) (u i : σ) :
    (matchingData h).B u i =
      area t (inputs R) (evenDir R u + oddDir R u) (oddDir R i) l := by
  rw [area_add]
  rfl

lemma matching_degree [Nontrivial R] (h : PassesFull R (t+1) l) (u : σ) :
    Below univ ((matchingData h).B u) t := by
  intro i _ hne
  rw [matching_B] at hne ⊢
  apply area_degree _ _ _ _ _ _ _ _ hne
  · rintro (x | x) <;> simp [inputs]
  · rintro (x | x) <;> by_cases hx : x = u <;> simp [evenDir, oddDir, basis, hx]
  · rintro (x | x) <;> by_cases hx : x = i <;> simp [oddDir, basis, hx]

end PrimeObstruction.Integral
