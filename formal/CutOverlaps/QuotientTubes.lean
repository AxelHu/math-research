import CutOverlaps.QuotientAC

/-! A heavy ball at the inserted point furnishes a witness
for the deleted-coordinate cell. The source of the witness
is always the original probability law. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter
open scoped Classical RealInnerProductSpace Function
namespace CutOverlaps.Dictionary.Past.Quotient
open Transfer Packet Components Phase Dynamic
open Finset
variable {K I : Type*} [Fintype K] [Fintype I] {V : Plane K}
    {v w : I → Space K} {δ : ℝ}

variable {A : Type*} [Fintype A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A] (p : Process A)
    {s : A → RatioMark K} {c : A → Space K}
    (r : ClockRange s) (norm : Layout.normalized s c)

variable (R : DualRows V v) (U : Change V v w δ)


def coefficient (s : A → RatioMark K) (f : Prefix A) :=
  2*diameter K / (multiply s f.1 f.2).ratio

def colours (K I : Type*) [Fintype K] [Fintype I] :=
  Fintype.card ((K → Fin 7) × (I → Fin 7)) / Real.log 2

omit [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem inserted_near {u : Axis K} {k : ℕ} {x y : Path A} (f : Prefix A)
    (meet : (witness r norm u k (insertWord f x) ∩
      witness r norm u k (insertWord f y)).Nonempty) :
    dist (sight r norm (turn s f u.val) y) (sight r norm (turn s f u.val) x) ≤
      coefficient s f * period k := by
  have h := close_witness r norm u meet
  rw [insert_distance] at h
  rw [coefficient,div_mul_eq_mul_div,le_div_iff₀ (multiply s f.1 f.2).pos,mul_comm]
  exact h

omit [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem common_size (s : A → RatioMark K) (f : I → Prefix A) :
    ∃ M : ℝ, 0 < M ∧ ∀ i, 2*coefficient s (f i) ≤ M ∧
      R.weight*2*coefficient s (f i) ≤ M := by
  let c (i : I) := max (2*coefficient s (f i)) (R.weight*2*coefficient s (f i))
  obtain ⟨m,h⟩ := (Set.finite_range c).bddAbove
  exact ⟨max 1 m,zero_lt_one.trans_le (le_max_left _ _),
    fun i => max_le_iff.mp ((h (Set.mem_range_self i)).trans (le_max_right _ _))⟩

theorem deleted_cost {M : ℝ} (mp : 0 < M) (u : Axis K) (f : I → Prefix A)
    (size : ∀ i, 2*coefficient s (f i) ≤ M ∧ R.weight*2*coefficient s (f i) ≤ M)
    (turns : ∀ i, w i = turn s (f i) u.val)
    {t : ℝ} {k : ℕ} {G : Set (Path A)} (mg : MeasurableSet G)
    (inside : G ⊆ pulled f (heavy p r norm u k t)) (i : I) :
    cost p.law G ((dualRead r norm R U).omitCoord
      ((transverse r norm (cross U)).cells k M univ) M k i) ≤
      p.law.real G * (t*k) + colours K I := by
  let W (x : Path A) := witness r norm u k (insertWord (f i) x)
  have paid (x) (hx : x ∈ G) : tolerance (t*k) ≤ p.law.real (W x) :=
    le_of_lt (show insertWord (f i) x ∈ heavy p r norm u k t from
      Set.mem_iInter.mp (inside hx) i)
  apply heavy_cost p.law mg _ (labels r norm R U k M) W (t*k)
    (fun _ => witness_meas _ _ _ _ _) paid
  intro x y col meet
  apply deleting r norm R U mp (size i).1 (size i).2 i col
  rw [turns]
  exact inserted_near r norm _ meet

end CutOverlaps.Dictionary.Past.Quotient
