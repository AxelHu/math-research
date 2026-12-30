import PrimeObstruction.IntegralMagnus

/-! # Local coefficient tests over commutative rings -/

noncomputable section
namespace PrimeObstruction.Integral

open Finset

variable {R : Type*} [CommRing R] {ι Q : Type*}

def pull (π : ι → Q) (L : List (Q → R)) : List (ι → R) :=
  L.map (fun f => f ∘ π)

/-- Vanishing through degree d after projecting to the question alphabet. -/
def Passes (R : Type*) [CommRing R] (d : ℕ) (π : ι → Q) (w : Signed ι) : Prop :=
  ∀ L : List (Q → R), L ≠ [] → L.length ≤ d → coefficient (pull π L) w = 0

lemma passes_scalar (π : ι → Q) (w : Signed ι) {t : ℕ} (h : Passes R (t+1) π w)
    (Z : Q → R) (n : ℕ) (hn : n ≤ t) :
    scalar (Z ∘ π) w n = unitSeries R n := by
  cases n with
  | zero => simp [scalar_zero, unitSeries]
  | succ n =>
    rw [← coefficient_power]
    have he := h (List.replicate (n+1) Z)
      (by simp [List.replicate_succ]) (by simp; omega)
    simpa [pull, List.map_replicate, unitSeries] using he

lemma varied_pull (π : ι → Q) (Z V : Q → R) (n : ℕ)
    (f : List (ι → R) → R)
    (h : ∀ L : List (Q → R), L.length = n → f (pull π L) = 0) :
    varied (Z ∘ π) (V ∘ π) n f = 0 := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [varied]
    have h₀ := h (V :: List.replicate n Z) (by simp)
    simp only [pull, List.map_cons, List.map_replicate] at h₀
    rw [h₀, zero_add]
    refine ih _ fun l hl => ?_
    exact h (Z::l) (by simp [hl])

lemma passes_polar (π : ι → Q) (w : Signed ι) {t : ℕ} (h : Passes R (t+1) π w)
    (Z Y V : Q → R) :
    polar t (Z ∘ π) (Y ∘ π) (V ∘ π) w = 0 := by
  rw [← polar_varied]
  refine varied_pull π Z V _ _ fun l hl => ?_
  exact h (Y::l) (by simp) (by simp [hl])

theorem passes_area (π : ι → Q) (w : Signed ι) {t : ℕ} (h : Passes R (t+1) π w)
    (Z Y V : Q → R) :
    area t (Z ∘ π) (Y ∘ π) (V ∘ π) w = 0 := by
  rw [area, passes_polar π w h Z Y V, passes_polar π w h Z V Y, sub_zero]

lemma passes_upper (π : ι → Q) (w : Signed ι) {t : ℕ}
    (h : Passes R (t+1) π w) (Z Y : Q → R) :
    upper t (Z ∘ π) (Y ∘ π) w = 0 := by
  rw [upper_coefficient]
  have he := h (Y::List.replicate t Z) (by simp) (by simp)
  simpa only [pull, List.map_cons, List.map_replicate] using he

variable [Fintype Q] [DecidableEq Q]

def basis (R : Type*) [CommRing R] (q : Q) : Q → R := fun y => if y = q then 1 else 0

/-- The ordinary Magnus coefficient of the projected monomial given by qs. -/
def ordinary (R : Type*) [CommRing R] (π : ι → Q) (w : Signed ι)
    (qs : List Q) : R :=
  coefficient (pull π (qs.map (basis R))) w

def Through (R : Type*) [CommRing R] (d : ℕ) (π : ι → Q) (w : Signed ι) : Prop :=
  ∀ qs : List Q, qs ≠ [] → qs.length ≤ d → ordinary R π w qs = 0

lemma coefficient_split (π : ι → Q) (w : Signed ι) (A : List (Q → R))
    (f : Q → R) (B : List (Q → R)) :
    coefficient (pull π (A ++ f::B)) w =
    ∑ y : Q, f y * coefficient (pull π (A ++ basis R y :: B)) w := by
  induction w generalizing A with
  | nil =>
    have hz (v : ι → R) (L : List (ι → R)) : coefficient (v::L) [] = 0 := rfl
    cases A <;> simp [pull, hz]
  | cons i w ih =>
    rcases i with ⟨i,b⟩
    induction A with
    | nil =>
      have h := ih []
      simp only [List.nil_append, pull, List.map_cons] at h ⊢
      cases b
      · simp only [coefficient_backward, mul_sub, sum_sub_distrib, h]
        simp [Function.comp_apply, basis, ite_mul, mul_ite]
      · simp only [coefficient_forward, mul_add, sum_add_distrib, h]
        simp [Function.comp_apply, basis, ite_mul, mul_ite]
    | cons g L hr =>
      have h₁ := ih (g::L)
      have h₂ := ih L
      simp only [pull, List.map_cons, List.cons_append] at h₁ h₂ hr ⊢
      cases b
      · simp only [coefficient_backward, h₁, hr, mul_sub, sum_sub_distrib, mul_sum]
        congr 1
        refine sum_congr rfl fun y _ => ?_
        ring
      · simp only [coefficient_forward, h₁, h₂, mul_add, sum_add_distrib, mul_sum]
        congr 1
        refine sum_congr rfl fun y _ => ?_
        ring

lemma Through.passes {π : ι → Q} {w : Signed ι} {d : ℕ} (h : Through R d π w) :
    Passes R d π w := by
  have aux (L : List (Q → R)) (qs : List Q)
      (hn : 0 < qs.length + L.length) (hd : qs.length + L.length ≤ d) :
      coefficient (pull π (qs.map (basis R) ++ L)) w = 0 := by
    induction L generalizing qs with
    | nil =>
      simpa [ordinary] using h qs (by simp at hn; exact List.ne_nil_of_length_pos hn)
        (by simpa using hd)
    | cons f L ih =>
      rw [coefficient_split π w (qs.map (basis R)) f L]
      refine sum_eq_zero fun y _ => ?_
      have e := ih (qs++[y]) (by simp) (by simp at hd ⊢; omega)
      simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc,
        List.cons_append, List.nil_append] at e
      rw [e,mul_zero]
  intro L hn hd
  exact aux L [] (by simpa using List.length_pos_iff.mpr hn) (by simpa using hd)


variable {S : Type*} [CommRing S]

omit [Fintype Q] in
lemma basis_map (r : R →+* S) (q : Q) : r ∘ basis R q = basis S q := by
  funext i
  by_cases h : i = q <;> simp [basis, h]

omit [Fintype Q] in
lemma Through.map {π : ι → Q} {w : Signed ι} {d : ℕ}
    (h : Through R d π w) (r : R →+* S) : Through S d π w := by
  intro qs hn hd
  have e := congrArg r (h qs hn hd)
  rw [map_zero, ordinary, map_coefficient] at e
  unfold ordinary
  convert e using 2
  simp only [pull, List.map_map]
  refine List.map_congr_left fun i _ => ?_
  exact congrArg (fun f => f ∘ π) (basis_map r i).symm

end PrimeObstruction.Integral
