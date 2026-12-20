import SeparatedIndicators.GeometricWindow

/-! Independent statement checks for the geometric supplement. -/

open SeparatedIndicators.Window Finset
noncomputable section

#print chance
#print reward
#print suffix
#print cap
#print phase
#print profile
#print evenLevel

#check support_average
#check chance_joint
#check singleton_mean
#check suffix_mean
#check gap_pattern
#check gapped_mean
#check multiplier_formula
#check level_formula
#check shifted_peak
#check profile_step
#check threshold_expansion
#check cap_margin
#check critical_eq
#check phase_seam

example (n : ℕ) (θ : ℕ → ℝ) (hz : θ 0 = 0)
    (hb : ∀ i ≤ n, 0 ≤ θ i ∧ θ i ≤ 1/6) :
    ∃ (α : Type) (_ : Fintype α) (π : α → ℝ) (E : ℕ → α → Prop),
      (∀ a, 0 ≤ π a) ∧ ∑ a, π a = 1 ∧
      (∀ i ≤ n, chance π (E i) = θ i) ∧
      (∀ i < n, ∀ a, E i a → ¬E (i+1) a) ∧
      ∀ i j, i < j → j ≤ n → chance π (fun a => E i a ∧ E j a) ≤ θ i/5 :=
  path_law n θ hz hb

example {α : Type} [Fintype α] {π : α → ℝ} {I O L : α → Prop}
    {R t w V B b x W Θ s : ℝ} {g : α → ℝ}
    (hπ : ∀ a, 0 ≤ π a) (hs : ∑ a, π a = 1)
    (ha : ∀ a, I a → ¬O a) (ht : w^2+2*w*t = 1)
    (hj : chance π (fun a => O a ∧ L a) ≤ chance π O/5)
    (hb : B = V + chance π I*R - t*(chance π O*(w*V)))
    (he : chance π O ≤ Θ) (hc : 1 ≤ B-Θ*(w*((w+t)*V)))
    (hx : 0 ≤ x) (hw : 0 ≤ W) (hm : x*b^2/2 ≤ 4/5*Θ*W)
    (hfull : s ≤ B) (hgap : s ≤ Real.sqrt (1+x^2*b^2))
    (h0 : ∀ a, 0 ≤ g a)
    (hn : ∀ a, ¬O a → suffix I O R t w V a ≤ g a)
    (hl : ∀ a, ¬L a → x*W ≤ g a) :
    s ≤ ∑ a, π a*g a :=
  gapped_mean hπ hs ha ht hj hb he hc hx hw hm hfull hgap h0 hn hl

example {t A : ℝ} (ht : 0 < t) (lt : t < 1) (ha : 0 < A)
    (hz : (t*A)^2 < 1) (e : ℝ) :
    profile t (t*A) (t*A) e < profile t A (t*(t*A)) e ↔
      t*A^2*(1-(t*A)^2)/(1+t*A^2) < e :=
  even_sign ht lt ha hz e

example : phase (1/2) = 0 ∧ phase 0 = (Real.sqrt 2 - 1)/2 :=
  ⟨phase_middle,phase_origin⟩

#print load
#print matched
#check join_iff
#check join_expansion
#check load_gap
#check load_next
#check certificate

example (n : ℕ) (V B θ : ℕ → ℝ) {t w : ℝ}
    (hw : 0 ≤ w) (ht : w^2+2*w*t = 1)
    (hz : θ 0 = 0) (hend : θ n = 0)
    (hp : ∀ i ≤ n, 0 ≤ θ i ∧ θ i ≤ 1/6)
    (hv : ∀ i ≤ n, 0 ≤ V i)
    (hb : ∀ i, 1 ≤ i → i ≤ n →
      B i = V i + θ (i-1)*(w*V (i-1)) - t*(θ i*(w*V i)))
    (ha : ∀ i < n, θ i*(V (i+1)-t*V i) = 0)
    (h1 : ∀ i, 1 ≤ i → i ≤ n → 1 ≤ B i-(w+t)*(θ i*(w*V i)))
    (hm : ∀ i j, 1 ≤ i → i+2 ≤ j → j ≤ n → 0 < θ i →
      ∃ Θ : ℝ, θ i ≤ Θ ∧ 1 ≤ B i-Θ*(w*((w+t)*V i)) ∧
        w^2*(B j)^2/2 ≤ 4/5*Θ*V j) :
    ∃ (α : Type) (_ : Fintype α) (π : α → ℝ) (E : ℕ → α → Prop),
      (∀ a, 0 ≤ π a) ∧ ∑ a, π a = 1 ∧
      (∀ i ≤ n, chance π (E i) = θ i) ∧
      (∀ i < n, ∀ a, E i a → ¬E (i+1) a) ∧
      chance π (E n) = 0 ∧
      (∀ i, 1 ≤ i → i ≤ n → 1 ≤ ∑ a, π a*matched E V t w i a) ∧
      (∀ i, 1 ≤ i → i < n → B i ≤ ∑ a,
        π a*max (matched E V t w i a) (w*matched E V t w (i+1) a)) ∧
      ∀ i j, 1 ≤ i → i+2 ≤ j → j ≤ n → ∀ x s : ℝ, 0 ≤ x → x ≤ w^2 →
        s ≤ B i → s ≤ Real.sqrt (1+x^2*(B j)^2) →
        s ≤ ∑ a, π a*max (matched E V t w i a) (x*matched E V t w j a) :=
  certificate n V B θ hw ht hz hend hp hv hb ha h1 hm
