import CutOverlaps.SeparatedWords

/-! One continuation against a set of sufficiently small diameter.
No convexity or measurability of the obstacle is required. -/

noncomputable section
open Set MobiusOverlaps.Cuts
namespace CutOverlaps.Avoid
open Components

variable {A X : Type*} [MetricSpace X] {f : A → Action X}
    {D a : ℕ} {δ r : ℝ}

def Lower (f : A → Action X) (D : ℕ) : Prop :=
  ∀ b x y, dist x y ≤ (2:ℝ)^D * dist ((f b).map x) ((f b).map y)

theorem Lower.word (h : Lower f D) (n : ℕ) (w : Path A) (x y : X) :
    dist x y ≤ (2:ℝ)^(D*n) * dist ((multiply f n w).map x) ((multiply f n w).map y) := by
  induction n generalizing x y with
  | zero => simp only [Nat.mul_zero,pow_zero,one_mul]; exact le_rfl
  | succ n ih =>
    refine (h (w n) x y).trans ?_
    have step := mul_le_mul_of_nonneg_left
      (ih ((f (w n)).map x) ((f (w n)).map y)) (by positivity : (0:ℝ) ≤ 2^D)
    simpa only [multiply,Action.product_apply,Nat.mul_succ,add_comm (D*n),pow_add,mul_assoc]
      using step

def Thin (E : Set X) (r : ℝ) := ∀ x ∈ E, ∀ y ∈ E, dist x y ≤ r

def outside (f : A → Action X) (m : ℕ) (E : Set X) :=
  {w : Path A | ∀ x, (multiply f m w).map x ∉ E}

variable [Nonempty A]

theorem escape (h : Lower f D) (gap : Separated f a δ)
    {E : Set X} (thin : Thin E r) {t : ℕ}
    (small : (2:ℝ)^(D*t) * r ≤ δ) (u : Word A t) :
    ∃ v : Word A a, ∀ x, (point f t u).map ((point f a v).map x) ∉ E := by
  obtain ⟨v,w,far⟩ := gap
  by_cases good : ∀ x, (point f t u).map ((point f a v).map x) ∉ E
  · exact ⟨v,good⟩
  push Not at good
  obtain ⟨x,hx⟩ := good
  refine ⟨w,fun y hy => ?_⟩
  have near := mul_le_mul_of_nonneg_left (thin _ hx _ hy)
    (by positivity : (0:ℝ) ≤ 2^(D*t))
  exact (far x y).not_ge ((h.word t (extend u) _ _).trans (near.trans small))

theorem trial (h : Lower f D) (gap : Separated f a δ)
    {E : Set X} (thin : Thin E r) {t m : ℕ} (room : t+a ≤ m)
    (small : (2:ℝ)^(D*t) * r ≤ δ) (u : Word A t) :
    ∃ v : Word A a, cylinder 0 u ∩ cylinder t v ⊆ outside f m E := by
  obtain ⟨v,good⟩ := escape h gap thin small u
  refine ⟨v,?_⟩
  rintro w ⟨hw,hv⟩ x
  have first : multiply f t w = point f t u := (multiply_depends f t).value hw
  have segment : block 0 a (shift t w) = block t a w := by
    funext i
    simp [block,shift,add_comm]
  have next : multiply f a (shift t w) = point f a v :=
    (multiply_depends f a).value (segment.trans hv)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le room
  rw [multiply_add f (t+a),multiply_add f t,first,next,Action.product_apply,
    Action.product_apply]
  exact good _

end CutOverlaps.Avoid
