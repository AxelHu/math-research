import PlaneGap

/-! Independent statements in ordinary sums, probabilities and integrals.
Natural logarithms are used throughout. -/

noncomputable section

namespace SelectedInformation

open Real Finset MeasureTheory

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]

def posterior (p : A → ℝ) (E : A → Bool) (v : ℕ → A → B) (j : ℕ) (x : A) :=
  (∑ y with v j y = v j x, if E y then p y else 0) /
    (∑ y with v j y = v j x, p y)

theorem selected_posterior (p : A → ℝ) (h0 : ∀ a, 0 ≤ p a)
    (h1 : ∑ a, p a = 1) (E : A → Bool)
    (he : 0 < ∑ a, if E a then p a else 0)
    (v : ℕ → A → B) (v0 : ∀ x y, v 0 x = v 0 y)
    (refineView : ∀ {i j}, i ≤ j → ∀ {x y}, v j x = v j y → v i x = v i y)
    (w : ℕ → A → ℝ) (visible : ∀ j, ∀ {x y}, v j x = v j y → w j x = w j y)
    (w0 : ∀ j x, 0 ≤ w j x) (w1 : ∀ j x, w j x ≤ 1)
    (m : ℕ) (l r : ℕ → ℕ) (hl : ∀ j < m, l j ≤ r j)
    (hr : ∀ j, j+1 < m → r j ≤ l (j+1)) :
    let q := ∑ a, if E a then p a else 0
    let L := fun j x => log (posterior p E v j x)
    (∑ t ∈ range m, ∑ x, ((if E x then p x else 0) / q) *
      (∑ j ∈ Ico (l t) (r t), w j x * (L (j+1) x - L j x)) ^ 2) ≤ 160 / √q := by
  let P : PlaneGap.Law A := ⟨p,h0,h1⟩
  let V : PlaneGap.View A B := ⟨v,v0,refineView⟩
  exact P.posterior_bound E V he (w := w) ⟨visible,w0,w1⟩ (m := m) ⟨l,r,hl,hr⟩

variable {I G : Type*} [DecidableEq I] [Fintype I] [DecidableEq A]
  [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd G]

def draw (p : I → A → ℝ) (x : I → A) : ℝ := ∏ i, p i (x i)

def level (p : I → A → ℝ) (c : I → A → G) (v : ℕ → G → B)
    (j : ℕ) (x : I → A) (z : G) : ℝ :=
  -log (∑ y with v j ((∑ i, c i (y i)) + z) = v j ((∑ i, c i (x i)) + z), draw p y)

def score (p : I → A → ℝ) (c : I → A → G) (v : ℕ → G → B) (μ : Measure G)
    (w : ℕ → ℝ) (l r : ℕ) (x : I → A) : ℝ :=
  ∫ z, ∑ j ∈ Ico l r, w j * (level p c v (j+1) x z - level p c v j x z) ∂μ

theorem translated_information [MeasurableSpace B] [MeasurableSingletonClass B]
    (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsAddRightInvariant]
    (p : I → A → ℝ) (h0 : ∀ i a, 0 < p i a) (h1 : ∀ i, ∑ a, p i a = 1)
    (c : I → A → G) (v : ℕ → G → B) (v0 : ∀ x y, v 0 x = v 0 y)
    (refineView : ∀ {i j}, i ≤ j → ∀ {x y}, v j x = v j y → v i x = v i y)
    (hv : ∀ j, Measurable (v j)) (w : ℕ → ℝ)
    (w0 : ∀ j, 0 ≤ w j) (w1 : ∀ j, w j ≤ 1)
    (m : ℕ) (l r : ℕ → ℕ) (hl : ∀ j < m, l j ≤ r j)
    (hr : ∀ j, j+1 < m → r j ≤ l (j+1)) :
    let S := fun t => score p c v μ w (l t) (r t)
    (∑ t ∈ range m, ((∑ x, draw p x * S t x ^ 2) - (∑ x, draw p x * S t x) ^ 2)) ≤
    ∑ i, ∑ a, 160 * √(p i a) := by
  let d : I → PlaneGap.Law A := fun i => ⟨p i,fun a => (h0 i a).le,h1 i⟩
  let V : PlaneGap.View G B := ⟨v,v0,refineView⟩
  exact PlaneGap.Shift.haar_variance μ c V w hv w0 w1 d h0 (m := m) ⟨l,r,hl,hr⟩

omit [DecidableEq A] in
theorem allowed_children (p : A → ℝ) (hp : ∀ a, 0 < p a)
    (h1 : ∑ a, p a = 1) (v : ℕ → A → B) (v0 : ∀ x y, v 0 x = v 0 y)
    (refineView : ∀ {i j}, i ≤ j → ∀ {x y}, v j x = v j y → v i x = v i y)
    (s : ℕ → Bool) (C : ℕ → ℕ) (n : ℕ) (T : Finset A)
    (hc : ∀ j, j < n → s j = true → ∀ u,
      ((T.filter fun x => v j x = u).image (v (j+1))).card ≤ C j) :
    let I := fun j x => -log (∑ y with v j y = v j x, p y)
    (∑ x ∈ T, p x * exp (∑ j ∈ Ico 0 n,
      (if s j then (1 : ℝ) else 0) * (I (j+1) x - I j x))) ≤
    ∏ j ∈ range n, if s j then (C j : ℝ) else 1 := by
  let P : PlaneGap.Law A := ⟨p,fun a => (hp a).le,h1⟩
  let V : PlaneGap.View A B := ⟨v,v0,refineView⟩
  exact P.exponential_cost V hp s C n T hc

#print axioms selected_posterior
#print axioms translated_information
#print axioms allowed_children

end SelectedInformation

namespace StoppedInformation

open Real Finset

variable {A B C U D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype U]
  [DecidableEq B] [DecidableEq C] [DecidableEq U] [Nonempty D]

def information (p : A → ℝ) (history : ℕ → A → B) (value : ℕ → A → C)
    (j : ℕ) (x : A) :=
  log (∑ y with history j y = history j x, p y) -
    log (∑ y with history j y = history j x ∧ value j y = value j x, p y)

theorem visible_submeasure (p : A → ℝ) (hp : ∀ a, 0 < p a) (h1 : ∑ a, p a = 1)
    (history : ℕ → A → B) (value : ℕ → A → C)
    (refines : ∀ {i j}, i ≤ j → ∀ {x y}, history j x = history j y → history i x = history i y)
    (readable : ∀ j, ∀ {x y}, history (j+1) x = history (j+1) y → value j x = value j y)
    (n : ℕ) (M : ℕ → ℕ) (b : A → U) (T : D → A → Bool) (d H ε L : ℝ)
    (hH : 0 < H) (he : 0 < ε) (heH : ε ≤ 2*H) (hL : 0 < L)
    (hb : ∀ j, j < n → ∀ x, |d - information p history value j x| ≤ H)
    (hm : ∀ j, j < n → ∀ u,
      ∑ x with history j x = u, p x * (d - information p history value j x) ≤ 0)
    (hc : ∀ (f : U → D) j, j < n → ∀ u,
      ((univ.filter fun x => T (f (b x)) x = true ∧ history j x = u).image (value j)).card ≤ M j) :
    ∃ good : Finset A,
      (∑ x ∈ good, p x) ≥ 1 - exp (-(n : ℝ)*ε^2/(4*H^2)) -
        (∏ j ∈ range n, (M j : ℝ)) / L ∧
      ∀ u t, (∑ x ∈ good with b x = u ∧ T t x = true, p x) ≤
        L * (∑ x with b x = u, p x) / exp (n * (d-ε)) := by
  let P : PlaneGap.Law A := ⟨p,fun a => (hp a).le,h1⟩
  let R : PlaneGap.Reports A B C := ⟨history,value,refines,readable⟩
  have hi (j : ℕ) (x : A) : R.info P j x = information p history value j x := R.info_eq P j x
  apply R.visible P hp n M b T d H ε L hH he heH hL
  · simpa only [hi] using hb
  · simpa only [hi] using hm
  · intro f j hj u
    simpa only [PlaneGap.Reports.allowed,PlaneGap.testUnion,filter_filter] using hc f j hj u

#print axioms visible_submeasure

end StoppedInformation
