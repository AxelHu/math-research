import CutOverlaps.HistoryGuardEstimate

/-! A bundle uses the same leading and trailing word on every raw
map. One optional final letter can restore a nonreal multiplier.
The tail recursion includes arbitrary further copies of the entire
bundle, even if a later selection thins out the first level. -/
noncomputable section
open Set Filter Topology RealMultipliers MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Guard
variable {A : Type*} {q : Sim.Frame A} {Ω K : Set ℂ} {s : ℝ}
    {u w z : List A} {i j n : ℕ}

structure Bundle (q : Sim.Frame A) where
  W : Finset (List A)
  L : ℂ
  ne : L ≠ 0
  same : ∀ w ∈ W, lin q w = L
  single : InjOn (shift q) ↑W
  guard : List A
  tag : List A

namespace Bundle
variable (X : Bundle q)

def G := lin q X.guard
def T := lin q X.tag
def R := X.G * X.L * X.G * X.T
def pack (w : List A) := X.guard ++ w ++ X.guard ++ X.tag

theorem positive : X.G ≠ 0 := nonzero q X.guard
theorem regular : X.T ≠ 0 := nonzero q X.tag
theorem slope_ne : X.R ≠ 0 :=
  mul_ne_zero (mul_ne_zero (mul_ne_zero X.positive X.ne) X.positive) X.regular

theorem packed (hw : w ∈ X.W) : lin q (X.pack w) = X.R := by
  simp only [pack,lin_append,X.same _ hw,R,G,T]

theorem difference (hw : w ∈ X.W) (hu : u ∈ X.W) :
    shift q (X.pack w) - shift q (X.pack u) = X.G * (shift q w - shift q u) := by
  simp only [pack,shift_append,lin_append,X.same _ hw,X.same _ hu,G]
  ring

inductive Tail : ℂ → Prop
  | zero : Tail 0
  | push {δ : ℂ} {w u : List A} (hw : w ∈ X.W) (hu : u ∈ X.W) (h : Tail δ) :
      Tail ((shift q w - shift q u) + X.R * δ)

def clash (w u : List A) := ∃ δ : ℂ, X.Tail δ ∧ (shift q w - shift q u) + X.R * δ = 0

def gap (w u : List A) := (shift q w - shift q u) / (X.L * X.G)

theorem gap_ne (hw : w ∈ X.W) (hu : u ∈ X.W) (h : w ≠ u) : X.gap w u ≠ 0 :=
  div_ne_zero (sub_ne_zero.mpr (fun e => h (X.single hw hu e))) (mul_ne_zero X.ne X.positive)

theorem opposite (h : X.clash w u) : ∃ δ, X.Tail δ ∧ X.gap w u = -(X.G * X.T * δ) := by
  obtain ⟨δ,tail,e⟩ := h
  refine ⟨δ,tail,(div_eq_iff (mul_ne_zero X.ne X.positive)).mpr ?_⟩
  rw [eq_neg_of_add_eq_zero_left e,R]
  ring

end Bundle

namespace Series
variable [Fintype A] (r : Series q s)

omit [Fintype A] in
def L (i : ℕ) := lin q (r.live i).choose

omit [Fintype A] in
theorem same_L (hw : w ∈ r.W i) : lin q w = r.L i :=
  r.same _ _ hw _ (r.live i).choose_spec

def tag (t : ℝ) (z : List A) (i : ℕ) :=
  let g := lin q (r.pad t i)
  if (g * r.L i * g).im = 0 then z else []

def bundle (t : ℝ) (z : List A) (i : ℕ) : Bundle q :=
  ⟨r.W i,r.L i,nonzero _ _,fun _ hw => r.same_L hw,r.single i,r.pad t i,r.tag t z i⟩

theorem either (t : ℝ) (z : List A) (i : ℕ) : r.tag t z i = z ∨ r.tag t z i = [] := by
  unfold tag
  dsimp
  split <;> simp

theorem restored (t : ℝ) (i : ℕ) (hz : (lin q z).im ≠ 0) :
    (r.bundle t z i).R.im ≠ 0 := by
  let g := lin q (r.pad t i)
  let b := g * r.L i * g
  have pb : b ≠ 0 := mul_ne_zero (mul_ne_zero (nonzero _ _) (nonzero _ _)) (nonzero _ _)
  change (b * lin q (if b.im = 0 then z else [])).im ≠ 0
  split
  · rename_i h
    have e : b.re ≠ 0 := fun f => pb (Complex.ext f h)
    rw [Complex.mul_im,h,zero_mul,add_zero]
    exact mul_ne_zero e hz
  rename_i h
  rwa [lin_nil,mul_one]

end Series

end CutOverlaps.History.Sets.Guard
