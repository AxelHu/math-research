import Mathlib.Tactic.Ring

/-!
# Exact Taylor truncation for the exterior algebra lift of preprint #180

In the even commutative algebra, u, v, w denote the three tuples
η, λB, λξ, respectively. A word in the variable indices represents
a monomial. The derivatives use the product rule on words, so no
division by factorials is needed.
-/

set_option autoImplicit false

namespace NonicTraces

variable {ι R : Type*} [CommRing R]

/-- The pairwise products killed by the lifting construction.
The mixed products u_i v_j are allowed to be nonzero. -/
structure Cancellations (u v w : ι → R) : Prop where
  uu : ∀ i j, u i * u j = 0
  vv : ∀ i j, v i * v j = 0
  ww : ∀ i j, w i * w j = 0
  wu : ∀ i j, w i * u j = 0
  wv : ∀ i j, w i * v j = 0

/-- Value of a monomial in the indicated list of variables. -/
def value (x : ι → R) : List ι → R
  | [] => 1
  | i :: l => x i * value x l

/-- First directional derivative, by the product rule. -/
def differential (x u : ι → R) : List ι → R
  | [] => 0
  | i :: l => u i * value x l + x i * differential x u l

/-- Mixed second directional derivative, by the product rule. -/
def mixed (x u v : ι → R) : List ι → R
  | [] => 0
  | i :: l =>
      u i * differential x v l + v i * differential x u l + x i * mixed x u v l

def first (x u v : ι → R) (l : List ι) : R :=
  differential x u l + differential x v l

def second (x u v w : ι → R) (l : List ι) : R :=
  differential x w l + mixed x u v l

lemma kill_differential (x u : ι → R) {z : R} (h : ∀ i, z * u i = 0)
    (l : List ι) : z * differential x u l = 0 := by
  induction l with
  | nil => simp [differential]
  | cons i l ih =>
    calc
      _ = z * u i * value x l + x i * (z * differential x u l) := by
        rw [differential]
        ring
      _ = 0 := by rw [h i, ih]; ring

lemma kill_mixed (x u v : ι → R) {z : R}
    (h : (∀ i, z * u i = 0) ∨ (∀ i, z * v i = 0)) (l : List ι) :
    z * mixed x u v l = 0 := by
  induction l with
  | nil => simp [mixed]
  | cons i l ih =>
    rcases h with hu | hv
    · calc
        _ = z * u i * differential x v l + v i * (z * differential x u l) +
            x i * (z * mixed x u v l) := by rw [mixed]; ring
        _ = 0 := by rw [hu i, kill_differential x u hu, ih]; ring
    · calc
        _ = u i * (z * differential x v l) + z * v i * differential x u l +
            x i * (z * mixed x u v l) := by rw [mixed]; ring
        _ = 0 := by rw [hv i, kill_differential x v hv, ih]; ring

lemma kill_second (x u v w : ι → R) {z : R}
    (hw : ∀ i, z * w i = 0) (h : (∀ i, z * u i = 0) ∨ (∀ i, z * v i = 0))
    (l : List ι) : z * second x u v w l = 0 := by
  rw [second, mul_add, kill_differential x w hw, kill_mixed x u v h, add_zero]

lemma multiply_quadratics (a b c d e f t : R)
    (hbf : b * f = 0) (hce : c * e = 0) (hcf : c * f = 0) :
    (a + t * b + t ^ 2 * c) * (d + t * e + t ^ 2 * f) =
      a * d + t * (b * d + a * e) + t ^ 2 * (c * d + b * e + a * f) := by
  calc
    _ = a * d + t * (b * d + a * e) + t ^ 2 * (c * d + b * e + a * f) +
        t ^ 3 * (b * f + c * e) + t ^ 4 * (c * f) := by ring
    _ = _ := by rw [hbf, hce, hcf]; ring

lemma first_cons (x u v : ι → R) (i : ι) (l : List ι) :
    first x u v (i :: l) = (u i + v i) * value x l + x i * first x u v l := by
  unfold first
  rw [differential, differential]
  ring

lemma second_cons (x u v w : ι → R) (h : Cancellations u v w) (i : ι) (l : List ι) :
    second x u v w (i :: l) =
      w i * value x l + (u i + v i) * first x u v l + x i * second x u v w l := by
  unfold first second
  rw [differential, mixed]
  calc
    _ = w i * value x l + (u i + v i) * (differential x u l + differential x v l) +
        x i * (differential x w l + mixed x u v l) -
        u i * differential x u l - v i * differential x v l := by ring
    _ = _ := by
      rw [kill_differential x u (h.uu i), kill_differential x v (h.vv i), sub_zero, sub_zero]

/-- The expansion is exact for every scalar t and every monomial. -/
theorem exact_quadratic (x u v w : ι → R) (h : Cancellations u v w)
    (l : List ι) (t : R) :
    value (fun i => x i + t * (u i + v i) + t ^ 2 * w i) l =
      value x l + t * first x u v l + t ^ 2 * second x u v w l := by
  induction l with
  | nil => simp [value, first, second, differential, mixed]
  | cons i l ih =>
    have hu : ∀ j, u i * w j = 0 := fun j => by rw [mul_comm, h.wu]
    have hv : ∀ j, v i * w j = 0 := fun j => by rw [mul_comm, h.wv]
    have hbf : (u i + v i) * second x u v w l = 0 := by
      rw [add_mul, kill_second x u v w hu (.inl (h.uu i)),
        kill_second x u v w hv (.inr (h.vv i)), add_zero]
    have hce : w i * first x u v l = 0 := by
      rw [first, mul_add, kill_differential x u (h.wu i),
        kill_differential x v (h.wv i), add_zero]
    have hcf := kill_second x u v w (h.ww i) (.inl (h.wu i)) l
    rw [value, ih, multiply_quadratics _ _ _ _ _ _ _ hbf hce hcf,
      value, first_cons, second_cons x u v w h]

/-- In the localization take t = 1/g. If the second coefficient is g times
a polynomial c, multiplying the expanded monomial by g leaves exactly
the three regular terms on the right. -/
theorem cancel_pole (x u v w : ι → R) (h : Cancellations u v w)
    (l : List ι) (g t c : R) (ht : g * t = 1) (hc : second x u v w l = g * c) :
    g * value (fun i => x i + t * (u i + v i) + t ^ 2 * w i) l =
      g * value x l + first x u v l + c := by
  rw [exact_quadratic x u v w h, hc]
  calc
    _ = g * value x l + (g * t) * first x u v l + (g * t) ^ 2 * c := by ring
    _ = _ := by rw [ht, one_mul, one_pow, one_mul]

lemma value_append (x : ι → R) (a b : List ι) :
    value x (a ++ b) = value x a * value x b := by
  induction a with
  | nil => simp [value]
  | cons i l ih => simp [value, ih, mul_assoc]

lemma value_replicate (x : ι → R) (i : ι) (n : ℕ) :
    value x (List.replicate n i) = x i ^ n := by
  induction n with
  | zero => simp [value]
  | succ n ih => rw [List.replicate_succ, value, ih, pow_succ']

/-- The word representing the j-th coordinate of the binary degree-s tuple. -/
def veroneseWord (s j : ℕ) : List Bool :=
  List.replicate (s - j) false ++ List.replicate j true

theorem binary_cancel_pole (x u v w : Bool → R) (h : Cancellations u v w)
    (s j : ℕ) (g t c : R) (ht : g * t = 1)
    (hc : second x u v w (veroneseWord s j) = g * c) :
    g * ((x false + t * (u false + v false) + t ^ 2 * w false) ^ (s - j) *
         (x true + t * (u true + v true) + t ^ 2 * w true) ^ j) =
      g * (x false ^ (s - j) * x true ^ j) + first x u v (veroneseWord s j) + c := by
  have result := cancel_pole x u v w h (veroneseWord s j) g t c ht hc
  simp only [veroneseWord, value_append, value_replicate] at result
  exact result

end NonicTraces
