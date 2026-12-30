module
public import CommutingLifts.MatroidTestsImage

/-!
# Alternating upper tails are characters of the horizontal cycles
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace MatroidTests

open Finset Module Cumulants
open scoped Classical

open Equiv Cube Cube.Vertex Cube.Box Collisions Collisions.Staircase

namespace Band

variable {n m : ℕ} {K V : Type*} [Field K] {X : Box K n}

variable {D E : Type*} [AddCommGroup D] [AddCommGroup E]

/-- A finite alternating sum over successive levels, with first sign positive. -/
def window (f : Vertex n → D) : ℕ → ℕ → D
  | _, 0 => 0
  | k, b+1 => ∑ u ∈ level n k, f u - window f (k+1) b

def tail (k : ℕ) (f : Vertex n → D) := window f k (n+1-k)

theorem window_map (g : D →+ E) (f : Vertex n → D) (k b : ℕ) :
    g (window f k b) = window (g ∘ f) k b := by
  induction b generalizing k with
  | zero => exact map_zero _
  | succ b ih =>
    rw [window,window,map_sub,map_sum,ih]
    rfl

theorem tail_map (g : D →+ E) (f : Vertex n → D) (k : ℕ) :
    g (tail k f) = tail k (g ∘ f) :=
  window_map _ _ _ _

def exactFrom (X : Box K n) (k : ℕ) : Prop :=
  ∀ p, k < p → ∀ x, X.proj (p : ℕ) x = x → X.diff x = 0 → ∃ y, X.diff y = x

variable [Fintype V] [CharZero K] (A : Action V X) (hs : X.Commutes) {a : Fin m → ℕ}

theorem zero_close (k : ℕ) (hk : n < k) (ha : Antitone a) :
    Types.score (close A k) a = 0 := by
  have := finite_close A k
  have hz (x : X.cycles k) (u : Vertex n) : x.val u = 0 :=
    (fixed_iff _ _).mp x.prop.1 u (by have := Cube.bound u; omega)
  have : Subsingleton (X.cycles k) := ⟨fun x y =>
    Subtype.ext (funext fun u => (hz x u).trans (hz y u).symm)⟩
  exact vanish _ ha

omit [CharZero K] in
theorem inject (X : Box K n) (p : ℕ) : Function.Injective (entry X p) :=
  fun _ _ h => Subtype.ext (congrArg (fun x : layer X p => x.val) h)

include hs in
theorem window_score (ha : Antitone a) (k b : ℕ) (hh : n+1 ≤ k+b)
    (he : exactFrom X k) :
    window (fun u => Types.score (A.atV u) a) k b = Types.score (close A k) a := by
  induction b generalizing k with
  | zero =>
    rw [window,zero_close A k (by omega) ha]
  | succ b ih =>
    have := finite A (level n k)
    have := finite_close A k
    have := finite_close A (k+1)
    have e := Types.score_exact (entry_map k A) (step_map k hs A) (inject X k)
      (mid X k hs) (covers X k hs (he (k+1) (by omega))) ha
    rw [window,← sum A _ ha,ih (k+1) (by omega) (fun p hp => he p (by omega))]
    exact e.symm

include hs in
theorem cycle_score (ha : Antitone a) (k : ℕ) (he : exactFrom X k) :
    tail k (fun u => Types.score (A.atV u) a) = Types.score (close A k) a :=
  window_score A hs ha k (n+1-k) (by omega) he

include hs in
theorem cycle_bound (ha : Antitone a) (k : ℕ) (he : exactFrom X (k+1)) :
    tail k (fun u => Types.score (A.atV u) a) ≤ Types.score (close A k) a := by
  by_cases hk : n < k
  · rw [tail, Nat.sub_eq_zero_of_le hk, window, zero_close A k hk ha]
  have := finite A (level n k)
  have := finite_close A k
  have := finite_close A (k+1)
  rw [tail,show n+1-k = (n-k)+1 by omega,window,← sum A _ ha,
    window_score A hs ha (k+1) (n-k) (by omega) he]
  exact short_bound (entry_map k A) (step_map k hs A) (inject X k) (mid X k hs) ha

end Band

end MatroidTests

end
end CommutingLifts
