import PinnedFourier.RecordsMatrix
import PinnedFourier.RecordsStep

/-! A concrete model of the projected bins of lattice centres.
At any one parent we take the next side length as the spatial unit.
The offsets absorb both a change of origin and the common half-cell
shift from the lattice corner to the centre. -/

open Finset Matrix
noncomputable section
namespace PinnedFourier.Records

def latticeBound (κ : ℝ) : ℝ := (2 * (⌈24 / κ⌉₊ : ℝ) + 1)^4

theorem latticeBound_nonneg (κ : ℝ) : 0 ≤ latticeBound κ := by
  unfold latticeBound
  positivity

theorem latticeBound_le {κ : ℝ} (hk : 0 < κ) (hk' : κ ≤ 1) :
    latticeBound κ ≤ (51 / κ)^4 := by
  apply pow_le_pow_left₀ (by positivity)
  have hc := Nat.ceil_lt_add_one (show 0 ≤ 24 / κ by positivity)
  have h : 2 * (24 / κ + 1) + 1 ≤ 51 / κ := by
    field_simp
    linarith
  linarith

theorem int_interval_size (x : ℤ) (N : ℕ) :
    ((Icc (x - N) (x + N)).card : ℝ) = 2 * (N : ℝ) + 1 := by
  rw [Int.card_Icc]
  have h : (x + ↑N + 1 - (x - ↑N)).toNat = 2 * N + 1 := by omega
  rw [h]
  push_cast
  rfl

theorem lattice_card {α : Type*} {s : Finset α} {pos : α → Four → ℤ}
    (hi : Set.InjOn pos s) {A : Frame} (ha : ∀ i j, |A i j| ≤ 1)
    {κ : ℝ} (hk : 0 < κ) (hd : κ ≤ |A.det|) {e : Four → ℝ}
    (hf : ∀ x ∈ s, ∀ y ∈ s, ∀ i, ⌊A.mulVec (latticePoint (pos x)) i + e i⌋ =
      ⌊A.mulVec (latticePoint (pos y)) i + e i⌋) :
    (s.card : ℝ) ≤ latticeBound κ := by
  rcases s.eq_empty_or_nonempty with hempty|⟨y,hy⟩
  · rw [hempty,card_empty,Nat.cast_zero]
    exact latticeBound_nonneg _
  let N := ⌈24 / κ⌉₊
  let pieces := fun i => Icc (pos y i - N) (pos y i + N)
  have hm : Set.MapsTo pos s (Fintype.piFinset pieces) := by
    intro x hx
    refine Fintype.mem_piFinset.mpr fun i => mem_Icc.mpr ?_
    have h : |pos x i - pos y i| ≤ (N : ℤ) := lattice_gap ha hk hd (hf x hx y hy) i
    obtain ⟨h₀,h₁⟩ := abs_le.mp h
    omega
  have hcard := card_le_card_of_injOn pos hm hi
  apply le_trans (Nat.cast_le.mpr hcard)
  exact pi_size (s := pieces) fun i => (int_interval_size (pos y i) N).le

variable {α V : Type*}

def Quad.row (q : Quad V) : Four → V := ![q.first,q.second,q.third,q.fourth]

def Quad.frame (q : Quad V) (vec : V → Four → ℝ) : Frame :=
  Matrix.of (fun i => vec (q.row i))

structure Grid (T : Tree α V ℤ) (vec : V → Four → ℝ) where
  pos : α → α → Four → ℤ
  shift : V → α → ℝ
  inject : ∀ a, Set.InjOn (pos a) (T.kids a)
  unit_bound : ∀ v i, |vec v i| ≤ 1
  project : ∀ a, ∀ b ∈ T.kids a, ∀ v,
    T.bin v a b = ⌊dotProduct (vec v) (latticePoint (pos a b)) + shift v a⌋

namespace Grid
variable {T : Tree α V ℤ} {vec : V → Four → ℝ} (G : Grid T vec)

theorem common_mem {q : Quad V} {a b : α} {i j l m : ℤ}
    (hb : b ∈ T.common q a i j l m) :
    b ∈ T.kids a ∧ ∀ r, T.bin (q.row r) a b = ![i,j,l,m] r := by
  simp only [Tree.common,mem_filter] at hb
  obtain ⟨⟨⟨⟨h,h₀⟩,h₁⟩,h₂⟩,h₃⟩ := hb
  exact ⟨h,fun r => by fin_cases r <;> first | exact h₀ | exact h₁ | exact h₂ | exact h₃⟩

include G in
theorem inverse_bound {q : Quad V} {κ : ℝ} (hk : 0 < κ) (hd : κ ≤ |(q.frame vec).det|)
    (a : α) : T.InverseBound q (latticeBound κ) a := by
  intro i j l m
  have hsub : T.common q a i j l m ⊆ T.kids a := fun _ hb => (common_mem hb).1
  refine lattice_card ((G.inject a).mono hsub) (A := q.frame vec)
    (fun _ _ => G.unit_bound _ _) hk hd (e := fun r => G.shift (q.row r) a) ?_
  intro x hx y hy r
  have he := ((common_mem hx).2 r).trans ((common_mem hy).2 r).symm
  rw [G.project a x (hsub hx),G.project a y (hsub hy)] at he
  exact he

end Grid
end PinnedFourier.Records
