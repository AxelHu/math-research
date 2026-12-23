import CutOverlaps.PacketGainRowGuard

/-! Only the collision witnesses and the actual finite observation
lower bound are needed at each layer. The length of the trial row
is the prescribed ceiling, with no hidden terminal scale. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Phase Line

variable {K : Set unitInterval} (q : Source K)

namespace Source
open Filter
open CollisionSum (wordLaw guardWitness Row)

variable {G : Type} {X : Type*} [Fintype G] [Fintype X] [MetricSpace X]
    (g : q.A → G) (u : q.A → X) {n r : ℕ} {R ζ ε C b : ℝ} {p : X → ℝ}

def Layer (R b ε ζ C x : ℝ) : Prop :=
  let k := ⌈x^2⌉₊
  ∃ l : ℕ, (l:ℝ) ≤ ε/10*k ∧ ∃ (V : Type) (z : Row G k → Row X k → V),
    (∀ a d : Row X k, (∀ i, Scale.part R x (d i) = Scale.part R x (a i)) →
      guardWitness (wordLaw (q.prior g) k) z (Scale.part R (2*x)) b a d) ∧
    (1-ε/10) * entropy q.paths univ (q.actual g u z) (q.coarseRow g u k R x) ≤
      q.rowInfo k l (q.coarseRow g u k R x) ((2+5*ζ)*x) + C

private theorem length_bound {x ε : ℝ} (large : 2 ≤ x) (small : ε < 1/2)
    {l : ℕ} (extra : (l:ℝ) ≤ ε/10*⌈x^2⌉₊) :
    ((⌈x^2⌉₊+l:ℕ):ℝ) ≤ (1+ε/10)*⌈x^2⌉₊ ∧ ((⌈x^2⌉₊+l:ℕ):ℝ) ≤ x^3 := by
  rw [Nat.cast_add,add_mul,one_mul]
  refine ⟨add_le_add le_rfl extra,?_⟩
  have sl := mul_le_mul_of_nonneg_right small.le (Nat.cast_nonneg ⌈x^2⌉₊ : (0:ℝ) ≤ _)
  have floor := Nat.ceil_lt_add_one (sq_nonneg x)
  have sq : 4 ≤ x^2 := by nlinarith only [large]
  have room' := mul_le_mul_of_nonneg_left large (sq_nonneg x)
  linarith only [extra,sl,floor,sq,room']

def Room (n : ℕ) (ζ : ℝ) : Prop :=
  ∀ x : ℝ, n ≤ x → 2 ≤ x ∧ 4 ≤ ζ*x ∧ x^5 ≤ (depth ((1-ζ)*x):ℝ)

theorem layers (law : Factors q.ν g u (q.prior g) p)
    (hp : ∀ a, 0 < p a) (pos : 0 < R) (card : (Fintype.card X:ℝ) ≤ R)
    (sensitive : q.Sensitive g u) (inv : q.Inverse r) (per : r ≤ n^2)
    (eps : ε < 1/2) (small : ζ < 1/20) (fits : Room n ζ)
    (tests : ∀ x : ℝ, n ≤ x → q.Layer g u R b ε ζ C x) :
    ∀ x : ℝ, n ≤ x → Nonempty (Scale.RowTest p q.track R b ε ζ (C+4*three) x) := by
  intro x hx
  obtain ⟨l,extra,V,z,witness,test⟩ := tests x hx
  obtain ⟨length,many⟩ := length_bound (fits x hx).1 eps extra
  have per' : (r:ℝ) ≤ x^2 :=
    (show (r:ℝ) ≤ (n:ℝ)^2 by exact_mod_cast per).trans
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hx 2)
  exact q.guard_row g u law hp pos card sensitive inv per' small (fits x hx)
    (Nat.le_ceil _) length many z witness test

theorem eventual_room (hz : 0 < ζ) (tiny : ζ < 1/20) :
    ∀ᶠ n : ℕ in Filter.atTop, Room n ζ := by
  obtain ⟨B,later⟩ := Filter.eventually_atTop.1 (room hz tiny)
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (Filter.eventually_ge_atTop B)] with n hn
  exact fun x hx => later x (hn.trans hx)

end Source
end DistinctPressure.PacketGain
