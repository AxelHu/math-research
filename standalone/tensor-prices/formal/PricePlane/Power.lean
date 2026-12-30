module

public import PricePlane.Execution

/-!
# Joint interpolation on the tensor power

The input is an arbitrary array indexed by the moving sites, with an
extra free reference index. The root of the tree carries its n-fold
tensor power, using an independent string enumeration at each site.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Plane

open Real Filter Fintype

variable {I : Type*} {A : Type*}
namespace Geometry

variable (G : Geometry I) (n : ℕ)

abbrev Single (A : Type*) := A → ((i : I) → Fin (G.d i)) → ℂ

def string (i : I) : G.Letter n i ≃ (Fin n → Fin (G.d i)) :=
  equivOfCardEq (by simp [Letter])

def tensorPower (X : G.Single A) : G.Signal n (Fin n → A) :=
  fun a x => ∏ j, X (a j) (fun i => G.string n i (x i) j)

end Geometry

variable [DecidableEq I] [Fintype I]
    {G : Geometry I} {n : ℕ} {t : I → ℝ} {lam merge : ℝ}
    {T : Table I} {l : List I} {z : ℝ}

theorem Runs.power (hn : 0 < n)
    (h : Runs G n t (fun i => G.fee lam i + merge/n) T l z) (X : G.Single A) :
    Execution G n t lam merge (G.tensorPower n X) (fun x => n*T x) l (n*z) := by
  have he := h.expand hn (G.tensorPower n X) 0
  rw [show gross n T 0 = fun x => n*T x by ext; simp [gross],add_zero] at he
  exact he

theorem joint_execution (hn : 0 < n) (ht : ∀ i, t i ∈ Set.Icc 0 1)
    (hc : Caps G.cap T) (q : Law I) (hm : marginal q = t)
    (s : ℕ) (lam merge : ℝ) (X : G.Single A) :
    ∃ u, Execution G n t lam merge (G.tensorPower n X) (fun x => n*T x) (rounds I s) u ∧
      u ≤ n * (q.mean T + (∑ i, G.cap i) / 2^(s+1) +
        ((s : ℝ)+1) * (lam * (∑ i, log (G.d i)))) + ((s : ℝ)+1)*card I*merge := by
  obtain ⟨z,hz,he⟩ := joint_interpolation hn ht hc q hm s lam (merge/n)
  refine ⟨_,hz.power hn X,(mul_le_mul_of_nonneg_left he (Nat.cast_nonneg n)).trans_eq ?_⟩
  have hx : (n : ℝ) ≠ 0 := by positivity
  conv_rhs =>
    enter [2,2]
    rw [← mul_div_cancel₀ merge hx]
  ring

theorem uniform_execution {ε : ℝ} (hε : 0 < ε) (K lam : ℝ) :
    ∃ s : ℕ, ∀ᶠ R : ℝ in atTop, ∀ G : Geometry I, (∀ i, G.l i ≤ K * R) →
      ∀ merge : ℝ, ∀ᶠ n : ℕ in atTop, 0 < n ∧
      ∀ (t : I → ℝ) (T : Table I) (q : Law I), (∀ i, t i ∈ Set.Icc 0 1) →
        Caps G.cap T → marginal q = t → ∀ X : G.Single A,
        ∃ u, Execution G n t lam merge (G.tensorPower n X) (fun x => n*T x) (rounds I s) u ∧
          u ≤ n * (q.mean T + ε*R*∑ i, log (G.d i)) := by
  obtain ⟨s,hs⟩ := uniform_interpolation (I := I) hε K lam
  refine ⟨s,?_⟩
  filter_upwards [hs] with R hr
  intro G hl merge
  filter_upwards [eventually_gt_atTop 0,hr G hl merge] with n hn h
  refine ⟨hn,?_⟩
  intro t T q ht hc hm X
  obtain ⟨z,hz,he⟩ := h t T q ht hc hm
  exact ⟨_,hz.power hn X,mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)⟩

end PhasePrices.Plane
