import SeparatedIndicators.PhaseRise

/-!
For given tail inclusions the first nonzero price after the head is b.
The remaining prefix values and caps do not involve the head inclusion.
This comparison applies to any number of prefixes, finite or infinite.
-/

noncomputable section
namespace SeparatedIndicators.Cubic

structure Model (A J : Type*) (r : ℝ) where
  bound : A → ℝ
  reward : A → ℝ
  price : A → J → ℝ
  balance : A → J → ℝ
  budget : A → J → ℝ
  hreward : ∀ a, reward a ≤ r - 1/2
  hprice : ∀ a j, price a j ≤ 1-r
  hbudget : ∀ a j, budget a j ≤ 1/2

variable {A J : Type*} {r : ℝ} (M : Model A J r)

def feasible (P : ℝ) (a : A) (x : ℝ) :=
  0 ≤ x ∧ x ≤ M.bound a ∧ x ≤ 2*(1-P) ∧
    ∀ j, P*((1-M.price a j)*x+M.balance a j) ≤ M.budget a j

def optimal (P F : ℝ) :=
  (∃ a x, feasible M P a x ∧ x+M.reward a = F) ∧
  (∀ a x, feasible M P a x → x+M.reward a ≤ F)

theorem move {P Q x : ℝ} {a : A} (hr : 0 < r) (hs : 2*r^2 = 1)
    (hp : 1/2 ≤ P) (hq : P < Q) (hu : Q ≤ r)
    (hf : floorValue r P ≤ x + M.reward a)
    (he : feasible M P a x) :
    feasible M Q a (x-step r P Q) := by
  have ht := step_bounds hr hs hp hq hu
  refine ⟨?_,?_,step_single he.2.2.1,?_⟩
  · linarith only [floor_le hr hs (hq.le.trans hu), M.hreward a, hf, ht.2]
  · linarith only [he.2.1, ht.1]
  · intro j
    exact step_prefix hr hs (by linarith only [hp]) hq
      (M.hprice a j) (M.hbudget a j) (he.2.2.2 j)

theorem model_rise {P Q F G : ℝ} (hr : 0 < r) (hs : 2*r^2 = 1)
    (hp : 1/2 ≤ P) (hq : P < Q) (hu : Q ≤ r)
    (hf : floorValue r P ≤ F) (he : optimal M P F) (hg : optimal M Q G) :
    P^2*F < Q^2*G := by
  obtain ⟨a,x,hx,ex⟩ := he.1
  have hm := move M hr hs hp hq hu (ex.symm ▸ hf) hx
  have hk := hg.2 a _ hm
  exact (rise hr hs hp hq hu hf).trans_le
    (mul_le_mul_of_nonneg_left (by linarith only [ex,hk]) (sq_nonneg Q))

end SeparatedIndicators.Cubic
