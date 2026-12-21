import CommonStates.Dichotomy

/-!
# The two sides of a finite gap

Time zero is in the future when the gap is zero. Past coordinates
are indexed in reverse order, starting at minus one.
-/

open MeasureTheory Set Filter

namespace CommonStates.Process

universe u

variable {Λ : Type u} [MeasurableSpace Λ]

def shift (x : ℤ → Λ) (i : ℤ) := x (i + 1)
def cut (k : ℕ) (x : ℤ → Λ) : (ℕ → Λ) × (ℕ → Λ) :=
  (fun i => x (-(i : ℤ) - 1), fun i => x ((k : ℤ) + i))

def prepend (a : Λ) (x : ℕ → Λ) : ℕ → Λ
  | 0 => a
  | i+1 => x i

def drop (x : ℕ → Λ) : ℕ → Λ := fun i => x (i+1)

theorem m_cut (k : ℕ) : Measurable (cut (Λ := Λ) k) :=
  (measurable_pi_lambda _ fun _ => measurable_pi_apply _).prodMk
    (measurable_pi_lambda _ fun _ => measurable_pi_apply _)

theorem m_shift : Measurable (shift (Λ := Λ)) :=
  measurable_pi_lambda _ fun _ => measurable_pi_apply _

theorem m_prepend (a : Λ) : Measurable (prepend a) := by
  apply measurable_pi_lambda
  intro i
  cases i with
  | zero => exact measurable_const
  | succ i => exact measurable_pi_apply i

theorem m_drop : Measurable (drop (Λ := Λ)) :=
  measurable_pi_lambda _ fun _ => measurable_pi_apply _

variable [MeasurableSingletonClass Λ]

def move (k : ℕ) : Joint.Branches (cut (Λ := Λ) k) (cut k ∘ shift) Λ where
  domain a := {x | x 0 = a}
  measurable a := (show Measurable (fun x : ℤ → Λ => x 0) from measurable_pi_apply _)
    (measurableSet_singleton a)
  cover x := ⟨x 0, rfl⟩
  left a := prepend a
  right _ := drop
  mLeft := m_prepend
  mRight _ := m_drop
  apply := by
    intro a x hx
    have h : x 0 = a := hx
    apply Prod.ext
    · funext i
      cases i with
      | zero => simpa [cut, shift, prepend] using h
      | succ i =>
        change x (-((i+1 : ℕ) : ℤ) - 1 + 1) = x (-(i : ℤ) - 1)
        congr 1
        omega
    · funext i
      change x ((k : ℤ) + i + 1) = x ((k : ℤ) + ((i+1 : ℕ) : ℤ))
      congr 1

def close (k : ℕ) : Joint.Branches (cut (Λ := Λ) (k + 1)) (cut k) Λ where
  domain a := {x | x k = a}
  measurable a := (show Measurable (fun x : ℤ → Λ => x k) from measurable_pi_apply _)
    (measurableSet_singleton a)
  cover x := ⟨x k, rfl⟩
  left _ := id
  right a := prepend a
  mLeft _ := measurable_id
  mRight := m_prepend
  apply := by
    intro a x hx
    have h : x k = a := hx
    refine Prod.ext ?_ ?_
    · rfl
    funext i
    cases i with
    | zero => simpa [cut, prepend] using h
    | succ i =>
      change x ((k : ℤ) + ((i+1 : ℕ) : ℤ)) = x (((k+1 : ℕ) : ℤ) + i)
      congr 1
      omega

variable [Countable Λ] {μ : Measure (ℤ → Λ)} [IsProbabilityMeasure μ]

theorem close_gap (k : ℕ)
    (hp : μ.map (cut k) ≪ (μ.map (cut k)).fst.prod (μ.map (cut k)).snd) :
    μ.map (cut 0) ≪ (μ.map (cut 0)).fst.prod (μ.map (cut 0)).snd := by
  induction k with
  | zero => exact hp
  | succ i ih =>
    exact ih (Joint.branches (m_cut _) (m_cut _) (close i)
      (Measure.AbsolutelyContinuous.rfl (μ := μ)) hp)

theorem at_gap (h : Ergodic shift μ) (k : ℕ) :
    let p := μ.map (cut k)
    p ⟂ₘ p.fst.prod p.snd ∨ p ≪ p.fst.prod p.snd :=
  Joint.dichotomy h (m_cut k) (move k)

theorem from_gap (h : Ergodic shift μ) (k : ℕ)
    (hn : ¬ μ.map (cut k) ⟂ₘ (μ.map (cut k)).fst.prod (μ.map (cut k)).snd) :
    μ.map (cut 0) ≪ (μ.map (cut 0)).fst.prod (μ.map (cut 0)).snd :=
  close_gap k ((at_gap h k).resolve_left hn)

end CommonStates.Process
