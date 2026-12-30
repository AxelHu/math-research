module
public import CommutingLifts.TiedBlocksSeries

/-!
# Division by a nilpotent linear pencil in formal series
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace TiedBlocks

open scoped Classical

open Module LinearMap
open DoublePass

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]

def ev (x : End K V) : ℕ → (ℕ → V) →ₗ[K] V
  | 0 => 0
  | j+1 => LinearMap.proj 0 + x.comp ((ev x j).comp (skip 1))

def delta (x : End K V) : End K (ℕ → V) := v - lift x

def divBy (x : End K V) (r : ℕ) : End K (ℕ → V) where
  toFun f i := ev x r (skip (K := K) (i+1) f)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

variable (x : End K V)

@[simp] theorem ev_zero (f : ℕ → V) : ev x 0 f = 0 := rfl

theorem ev_succ (j : ℕ) (f : ℕ → V) :
    ev x (j+1) f = f 0 + x (ev x j (skip (K := K) 1 f)) := rfl

theorem ev_diff (j : ℕ) (f : ℕ → V) :
    ev x (j+1) f = ev x j f + (x^j) (f j) := by
  induction j generalizing f with
  | zero => simp [ev_succ]
  | succ j ih =>
    rw [ev_succ x (j+1), ih, map_add, ev_succ, pow_succ', mul_apply_eq_comp, add_assoc]
    rfl

theorem ev_inter {y : End K W} (u : V →ₗ[K] W) (hu : ∀ a, u (x a) = y (u a))
    (j : ℕ) (f : ℕ → V) :
    u (ev x j f) = ev y j (lift u f) := by
  induction j generalizing f with
  | zero => simp
  | succ j ih => rw [ev_succ, ev_succ, map_add, hu, ih]; rfl

variable {x} {r : ℕ} (hx : x^r = 0)

include hx in
theorem ev_tail (f : ℕ → V) : ev x r f = f 0 + x (ev x r (skip (K := K) 1 f)) := by
  rw [← ev_succ, ev_diff x r, hx, LinearMap.zero_apply, add_zero]

include hx in
theorem ev_head (a : V) : ev x r (headOnly (K := K) a) = a := by
  rw [ev_tail hx, show skip (K := K) 1 (headOnly (K := K) a) = 0 from funext fun _ => rfl]
  simp

include hx in
theorem ev_shift (f : ℕ → V) : ev x r (v (K := K) f) = x (ev x r f) := by
  rw [ev_tail hx, v_zero, zero_add]
  rfl

include hx in
theorem ev_pow (j : ℕ) (f : ℕ → V) : ev x r ((v (K := K)^j) f) = (x^j) (ev x r f) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pow_succ', pow_succ' x, mul_apply_eq_comp, mul_apply_eq_comp, ev_shift hx, ih]

include hx in
theorem ev_delta (f : ℕ → V) : ev x r (delta x f) = 0 := by
  rw [delta, LinearMap.sub_apply, map_sub, ev_shift hx, ← ev_inter x x (fun _ => rfl), sub_self]

@[simp] theorem div_apply (x : End K V) (r : ℕ) (f : ℕ → V) (j : ℕ) :
    divBy x r f j = ev x r (skip (K := K) (j+1) f) := rfl

theorem skip_delta (x : End K V) (i : ℕ) (f : ℕ → V) :
    skip (K := K) (i+1) (delta x f) =
      skip (K := K) i f - lift x (skip (K := K) (i+1) f) := by
  ext
  simp [delta, ← add_assoc]

include hx in
theorem div_delta (f : ℕ → V) : divBy x r (delta x f) = f := by
  ext i
  rw [div_apply, skip_delta, map_sub, ← ev_inter x x (fun _ => rfl),
    ev_tail hx (skip (K := K) i f), skip_skip, add_comm 1 i, skip_head, add_sub_cancel_right]

include hx in
theorem delta_div (f : ℕ → V) :
    delta x (divBy x r f) = f - headOnly (K := K) (ev x r f) := by
  ext i
  rw [delta, LinearMap.sub_apply, Pi.sub_apply, Pi.sub_apply, lift_apply, div_apply]
  cases i with
  | zero => rw [ev_tail hx f, v_zero, headOnly_zero]; abel
  | succ i =>
    rw [v_succ, div_apply, ev_tail hx (skip (K := K) (i+1) f),
      skip_skip, add_comm 1 (i+1), skip_head, headOnly_succ]
    abel

include hx in
theorem ev_ker (f : ℕ → V) : ev x r f = 0 ↔ ∃ g, delta x g = f := by
  constructor
  · intro h
    exact ⟨_, by simpa [h] using delta_div hx f⟩
  · rintro ⟨g,rfl⟩
    exact ev_delta hx g

end TiedBlocks

end
end CommutingLifts
