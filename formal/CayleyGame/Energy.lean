import CayleyGame.Signs

/-!
# Quadratic evaluation of a signed word

The diagonal entries occur once. Each strict ordered pair occurs
twice, with its alternating sign. This integral identity avoids
division in the residue ring, including at the prime two.
-/

namespace CayleyGame

variable {X Q J : Type*}

lemma alt_sub (f g : X → ℤ) (w : List X) :
    alternating (fun x => f x - g x) w = alternating f w - alternating g w := by
  induction w with
  | nil => simp [alternating]
  | cons x w ih => simp only [alternating, ih]; ring

lemma alt_sum [Fintype J] (f : J → X → ℤ) (w : List X) :
    alternating (fun x => ∑ i, f i x) w = ∑ i, alternating (f i) w := by
  induction w with
  | nil => simp [alternating]
  | cons x w ih => simp only [alternating, ih, Finset.sum_sub_distrib]

lemma alt_mul (f : X → ℤ) (c : ℤ) (w : List X) :
    alternating (fun x => c * f x) w = c * alternating f w := by
  induction w with
  | nil => simp [alternating]
  | cons x w ih => simp only [alternating, ih, mul_sub]

lemma alt_dvd {m : ℤ} {f : X → ℤ} (h : ∀ x, m ∣ f x) (w : List X) :
    m ∣ alternating f w := by
  induction w with
  | nil => exact dvd_zero _
  | cons x w ih => exact dvd_sub (h x) ih

def energy (B : X → X → ℤ) : List X → ℤ
  | [] => 0
  | x :: w => B x x + energy B w - 2 * alternating (B x) w

lemma energy_map (B : Q → Q → ℤ) (a : X → Q) (w : List X) :
    energy B (w.map a) = energy (fun x y => B (a x) (a y)) w := by
  induction w with
  | nil => rfl
  | cons x w ih => rw [List.map_cons, energy, ih, alternating_map, energy]

lemma energy_sub (B C : X → X → ℤ) (w : List X) :
    energy (fun x y => B x y - C x y) w = energy B w - energy C w := by
  induction w with
  | nil => simp [energy]
  | cons x w ih => simp only [energy, ih, alt_sub]; ring

lemma energy_sum [Fintype J] (B : J → X → X → ℤ) (w : List X) :
    energy (fun x y => ∑ i, B i x y) w = ∑ i, energy (B i) w := by
  induction w with
  | nil => simp [energy]
  | cons x w ih =>
    simp only [energy, ih, alt_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]

lemma energy_mul (B : X → X → ℤ) (c : ℤ) (w : List X) :
    energy (fun x y => c * B x y) w = c * energy B w := by
  induction w with
  | nil => simp [energy]
  | cons x w ih => simp only [energy, ih, alt_mul]; ring

lemma energy_square (f : X → ℤ) (w : List X) :
    energy (fun x y => f x * f y) w = alternating f w ^ 2 := by
  induction w with
  | nil => simp [energy, alternating]
  | cons x w ih => simp only [energy, alternating, ih, alt_mul]; ring

lemma energy_mixed (f g : X → ℤ) (h : ∀ x, f x * g x = 0) (w : List X) :
    energy (fun x y => f x * g y) w = 2 * mixed f g w := by
  induction w with
  | nil => simp [energy, mixed]
  | cons x w ih => simp only [energy, mixed, h, ih, alt_mul]; ring

lemma energy_dvd {B : X → X → ℤ} {m : ℤ} (h : ∀ x y, m ∣ B x y) (w : List X) :
    2*m ∣ energy B w - alternating (fun x => B x x) w := by
  induction w with
  | nil => simp [energy, alternating]
  | cons x w ih =>
    rw [energy, alternating]
    have hv := mul_dvd_mul_left 2 (alt_dvd (fun y => h y y) w)
    have hu := mul_dvd_mul_left 2 (alt_dvd (h x) w)
    convert dvd_sub (dvd_add ih hv) hu using 1
    ring

variable [Fintype Q] [DecidableEq Q]

lemma balanced_all {w : List Q} (h : ∀ x, alternating (delta x) w = 0) (f : Q → ℤ) :
    alternating f w = 0 := by
  have he : f = (fun x => ∑ y, f y * delta y x) := by funext x; simp [delta]
  rw [he, alt_sum (fun y x => f y * delta y x)]
  simp only [alt_mul, h, mul_zero, Finset.sum_const_zero]

lemma energy_local {w : List Q} {m : ℤ}
    (h0 : ∀ x, alternating (delta x) w = 0)
    (h2 : ∀ x y, x ≠ y → m ∣ mixed (delta x) (delta y) w) (B : Q → Q → ℤ) :
    2*m ∣ energy B w := by
  have he : B = fun x y => ∑ i, ∑ j, B i j * (delta i x * delta j y) := by
    funext x y
    simp [delta, mul_ite]
  rw [he, energy_sum (fun i x y => ∑ j, B i j * (delta i x * delta j y))]
  apply Finset.dvd_sum
  intro i _
  rw [energy_sum (fun j x y => B i j * (delta i x * delta j y))]
  apply Finset.dvd_sum
  intro j _
  rw [energy_mul]
  apply dvd_mul_of_dvd_right
  by_cases hij : i = j
  · rw [hij, energy_square, h0]
    simp
  · rw [energy_mixed _ _ (delta_disjoint hij)]
    exact mul_dvd_mul_left _ (h2 _ _ hij)

end CayleyGame
