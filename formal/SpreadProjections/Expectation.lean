import SpreadProjections.Means

/-! Scalar expectations and restriction on arbitrary finite observations. -/

noncomputable section
open Finset
open scoped Classical

namespace SpreadProjections


def Known {Ω H α : Type*} (f : Ω → H) (Y : Ω → α) : Prop :=
  ∀ x y, f x = f y → Y x = Y y

def Refines {Ω H K : Type*} (f : Ω → H) (g : Ω → K) : Prop := Known g f

theorem Refines.trans {Ω H K I : Type*} {f : Ω → H} {g : Ω → K} {h : Ω → I}
    (hf : Refines f g) (hg : Refines g h) : Refines f h :=
  fun x y hxy => hf x y (hg x y hxy)

namespace Law

variable {Ω H K ι : Type*} [Fintype Ω] (μ : Law Ω)

def ev (Y : Ω → ℝ) : ℝ := ∑ x, μ.w x * Y x

theorem ev_const (c : ℝ) : μ.ev (fun _ => c) = c := by
  rw [ev, ← sum_mul, μ.total, one_mul]

theorem ev_indicator (E : Ω → Prop) : μ.ev (fun x => mark (E x)) = μ.mass E := by
  simp [ev, mark, mass]

theorem ev_add (Y Z : Ω → ℝ) :
    μ.ev (fun x => Y x + Z x) = μ.ev Y + μ.ev Z := by
  simp only [ev, mul_add, sum_add_distrib]

theorem ev_sub (Y Z : Ω → ℝ) :
    μ.ev (fun x => Y x - Z x) = μ.ev Y - μ.ev Z := by
  simp only [ev, mul_sub, sum_sub_distrib]

theorem ev_scale (a : ℝ) (Y : Ω → ℝ) :
    μ.ev (fun x => a * Y x) = a * μ.ev Y := by
  rw [ev, ev, mul_sum]
  exact sum_congr rfl fun x _ => mul_left_comm _ _ _

theorem ev_sum (s : Finset ι) (Y : ι → Ω → ℝ) :
    μ.ev (fun x => ∑ i ∈ s, Y i x) = ∑ i ∈ s, μ.ev (Y i) := by
  simp only [ev, mul_sum]
  rw [sum_comm]

theorem ev_count (s : Finset ι) (E : ι → Ω → Prop) :
    μ.ev (fun x => count s (fun i => E i x)) = ∑ i ∈ s, μ.mass (E i) := by
  unfold count
  rw [ev_sum _ _ (fun i x => mark (E i x))]
  exact sum_congr rfl fun i _ => μ.ev_indicator (E i)

theorem ev_mono {A B : Ω → ℝ} (h : ∀ x, 0 < μ.w x → A x ≤ B x) :
    μ.ev A ≤ μ.ev B := by
  refine sum_le_sum fun x _ => ?_
  rcases (μ.nonneg x).eq_or_lt with hx|hx
  · rw [← hx, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left (h x hx) hx.le

theorem ev_congr {A B : Ω → ℝ} (h : ∀ x, 0 < μ.w x → A x = B x) :
    μ.ev A = μ.ev B :=
  le_antisymm (μ.ev_mono fun x hx => (h x hx).le) (μ.ev_mono fun x hx => (h x hx).ge)

def fibre (f : Ω → H) (h : H) := μ.posterior (fun x => f x = h)

def massAt (f : Ω → H) (x : Ω) := μ.mass (fun y => f y = f x)

theorem massAt_pos (f : Ω → H) {x} (hx : 0 < μ.w x) : 0 < μ.massAt f x :=
  μ.mass_of_mem _ hx rfl

theorem in_fibre (f : Ω → H) {x y} (hx : 0 < μ.w x)
    (hy : 0 < (μ.fibre f (f x)).w y) : f y = f x ∧ 0 < μ.w y :=
  μ.posterior_support (μ.massAt_pos f hx) hy

theorem fibre_eq (f : Ω → H) {x y} (hx : 0 < μ.w x) (hy : f y = f x) :
    (μ.fibre f (f x)).w y = μ.w y / μ.massAt f x := by
  have he := μ.posterior_weight (fun t => f t = f x) y
  rw [if_pos hy] at he
  exact (eq_div_iff (μ.massAt_pos f hx).ne').mpr ((mul_comm _ _).trans he)

theorem total_ev [Fintype H] (f : Ω → H) (Y : Ω → ℝ) :
    μ.ev Y = ∑ h, μ.mass (fun x => f x = h) * (μ.fibre f h).ev Y := by
  simp only [ev, mul_sum, ← mul_assoc, fibre, posterior_weight, ite_mul, zero_mul]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => by simp

theorem known_fibre (f : Ω → H) {Y : Ω → ℝ} (hk : Known f Y) {x} (hx : 0 < μ.w x) :
    (μ.fibre f (f x)).ev Y = Y x := by
  exact ((μ.fibre f (f x)).ev_congr (B := fun _ => Y x)
    (fun y hy => hk y x (μ.in_fibre f hx hy).1)).trans (ev_const _ _)

def conditional (f : Ω → H) (Y : Ω → ℝ) (x : Ω) := (μ.fibre f (f x)).ev Y

theorem ev_by_label [Fintype H] (f : Ω → H) (Y : H → ℝ) :
    μ.ev (fun x => Y (f x)) = ∑ h, μ.mass (fun x => f x = h) * Y h := by
  simp only [ev, mass, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => by simp

theorem ev_conditional [Fintype H] (f : Ω → H) (Y : Ω → ℝ) :
    μ.ev (μ.conditional f Y) = μ.ev Y := by
  exact (μ.ev_by_label f (fun h => (μ.fibre f h).ev Y)).trans (μ.total_ev f Y).symm

theorem pull_out (f : Ω → H) {C : Ω → ℝ} (hk : Known f C) (Y : Ω → ℝ)
    {x} (hx : 0 < μ.w x) :
    μ.conditional f (fun y => C y * Y y) x = C x * μ.conditional f Y x := by
  rw [conditional, conditional, ← ev_scale]
  exact ev_congr _ fun y hy => by rw [hk y x (μ.in_fibre f hx hy).1]

theorem replace_by_conditional [Fintype H] (f : Ω → H) {C : Ω → ℝ}
    (hk : Known f C) (Y : Ω → ℝ) :
    μ.ev (fun x => C x * Y x) = μ.ev (fun x => C x * μ.conditional f Y x) :=
  (μ.ev_conditional f _).symm.trans
    (μ.ev_congr fun _ hx => μ.pull_out f hk Y hx)

end Law

end SpreadProjections
