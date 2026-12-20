import ConditionalPowers.OriginalReturnCosets
import ConditionalPowers.OriginalBareSource
import ConditionalPowers.ClockFrames

/-! Genuine finite prefix similarities, their action on coded points, and
first crossings. All maps are read in the original composition order. -/

noncomputable section
open Set Real
namespace ConditionalPowers.OriginalReturnGeometry
open OriginalReturnWords ClockComposition
variable {A X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

def lin (L : A → X →L[ℝ] X) : List A → X →L[ℝ] X
  | [] => ContinuousLinearMap.id ℝ X
  | a::w => (L a).comp (lin L w)

def offset (L : A → X →L[ℝ] X) (b : A → X) : List A → X
  | [] => 0
  | a::w => b a + L a (offset L b w)

def act (L : A → X →L[ℝ] X) (b : A → X) (w : List A) (x : X) :=
  offset L b w + lin L w x

@[simp] theorem act_nil (L : A → X →L[ℝ] X) (b : A → X) (x : X) :
    act L b [] x = x := by simp [act,lin,offset]

@[simp] theorem act_cons (L : A → X →L[ℝ] X) (b : A → X) (a : A) (w : List A) (x : X) :
    act L b (a::w) x = b a + L a (act L b w x) := by
  simp [act,lin,offset,add_assoc]

theorem act_append (L : A → X →L[ℝ] X) (b : A → X) (u v : List A) (x : X) :
    act L b (u++v) x = act L b u (act L b v x) := by
  induction u with
  | nil => simp
  | cons a u ih => simp only [List.cons_append,act_cons,ih]

theorem on_code (L : A → X →L[ℝ] X) (b : A → X) (E : (ℕ → A) → X)
    (h : ∀ z, E z = b (z 0) + L (z 0) (E (fun i => z (i+1)))) (w : List A) :
    MapsTo (act L b w) (range E) (range E) := by
  induction w with
  | nil => intro x hx; rw [act_nil]; exact hx
  | cons a w ih =>
    intro x hx
    obtain ⟨z,hz⟩ := ih hx
    let y : ℕ → A := fun n => Nat.casesOn n a z
    refine ⟨y,?_⟩
    rw [h,act_cons,←hz]
    rfl

theorem lin_scale (L : A → X →L[ℝ] X) (d : A → ℝ)
    (hs : ∀ a x, ‖L a x‖ = exp (-d a) * ‖x‖) (w : List A) (x : X) :
    ‖lin L w x‖ = exp (-(w.map d).sum) * ‖x‖ := by
  induction w with
  | nil => simp [lin]
  | cons a w ih =>
    simp only [lin,ContinuousLinearMap.comp_apply,hs,ih,List.map_cons,List.sum_cons,
      neg_add,exp_add,mul_assoc]

theorem act_dist (L : A → X →L[ℝ] X) (d : A → ℝ) (b : A → X)
    (hs : ∀ a x, ‖L a x‖ = exp (-d a) * ‖x‖) (w : List A) (x y : X) :
    dist (act L b w x) (act L b w y) = exp (-(w.map d).sum) * dist x y := by
  rw [dist_eq_norm,dist_eq_norm,act,act,add_sub_add_left_eq_sub,←map_sub,lin_scale L d hs]

def initial : ℕ → (ℕ → A) → List A
  | 0,_ => []
  | n+1,z => z 0 :: initial n (drop z 1)

theorem initial_time (d : A → ℝ) (n : ℕ) (z : ℕ → A) :
    ((initial n z).map d).sum = OrdinaryStop.elapsed d z n := by
  induction n generalizing z with
  | zero => simp [initial,OrdinaryStop.elapsed]
  | succ n ih =>
    rw [initial,List.map_cons,List.sum_cons,ih,Nat.add_comm n 1,
      elapsed_add]
    simp [OrdinaryStop.elapsed]

theorem through (L : A → X →L[ℝ] X) (b : A → X) (E : (ℕ → A) → X)
    (h : ∀ z, E z = b (z 0) + L (z 0) (E (fun i => z (i+1))))
    (n : ℕ) (z : ℕ → A) :
    ∃ y ∈ range E, act L b (initial n z) y = E z := by
  induction n generalizing z with
  | zero => exact ⟨E z,mem_range_self z,act_nil _ _ _⟩
  | succ n ih =>
    obtain ⟨y,hy,he⟩ := ih (drop z 1)
    refine ⟨y,hy,?_⟩
    have e : drop z 1 = (fun i => z (i+1)) := by funext i; simp [drop,Nat.add_comm]
    rw [initial,act_cons,he,e,←h z]

theorem crossing (d : A → ℝ) {δ B t : ℝ} (hp : 0 < δ) (hl : ∀ a, δ ≤ d a)
    (hu : ∀ a, d a ≤ B) (ht : 0 < t) (z : ℕ → A) :
    ∃ n : ℕ, t ≤ ((initial n z).map d).sum ∧ ((initial n z).map d).sum ≤ t+B := by
  let N := ⌈t / δ⌉₊
  have hN : ∀ y, t-0 ≤ OrdinaryStop.elapsed d y N := by
    intro y
    rw [sub_zero]
    exact ((div_le_iff₀ hp).mp (Nat.le_ceil _)).trans (OrdinaryStop.elapsed_lower d y N δ hl)
  let n := OrdinaryStop.cutIndex d (t-0) N hN z
  have h := ClockFrames.residual_bounds d z 0 t N hN
  change 0 ≤ 0 + OrdinaryStop.elapsed d z n - t ∧ _ at h
  refine ⟨n,?_⟩
  rw [initial_time]
  have hn : 0 < n := by
    by_contra! e
    have he := h.2.2 (Nat.eq_zero_of_le_zero e)
    linarith [h.1]
  exact ⟨by linarith [h.1], by linarith [h.2.1 hn,hu (z (n-1))]⟩

end ConditionalPowers.OriginalReturnGeometry
