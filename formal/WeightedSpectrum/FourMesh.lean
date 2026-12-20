import WeightedSpectrum.FourKernel

/-! Uniform incidence bounds for the first-crossing cylinders, including
points on dyadic boundaries and a possible overshoot by a whole letter. -/

noncomputable section
namespace WeightedSpectrum.Four.System
open Finset
open Affine (in_bins bins)
variable (S : System)

def crossing (n : ℕ) := S.stops (S.depth*n) (2^n)
def leftCell (n : ℕ) (w : Word) := ⌊(2:ℝ)^n * S.act w 0⌋₊

theorem leftCell_mem (n : ℕ) (w : Word) : S.leftCell n w ∈ bins n := by
  have h := S.act_range w (show (0:ℝ) ∈ Set.Icc (0:ℝ) 1 from ⟨le_rfl,zero_le_one⟩)
  exact in_bins ⟨h.1,h.2.trans (by norm_num)⟩ n

def neighbors (i : ℕ) : Finset ℕ := {i,i+1}

theorem neighbors_card (i : ℕ) : (neighbors i).card ≤ 2 := by
  simp [neighbors]

def origins (m j : ℕ) : Finset ℕ :=
  let a := ⌊(j : ℝ)/2^m⌋₊
  {a-1,a}

theorem origins_card (m j : ℕ) : (origins m j).card ≤ 2 :=
  (card_insert_le _ _).trans_eq (by rw [card_singleton])

def preCells (w : Word) (n m j : ℕ) : Finset ℕ :=
  let k := ⌊((j:ℝ)-2^(n+m)*S.act w 0) / (2^n*weight S.factor w)⌋₊
  Ico k (k + (S.b + 1))

theorem preCells_card (w : Word) (n m j : ℕ) :
    (S.preCells w n m j).card ≤ S.b+1 := by
  simp [preCells, Nat.card_Ico]

variable {S} {n : ℕ} {w : Word} {x : ℝ}

private theorem within (hw : w ∈ S.crossing n) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    (S.leftCell n w:ℝ) ≤ 2^n*S.act w x ∧
      2^n*S.act w x < (S.leftCell n w:ℝ) + 2 := by
  have ha := (S.dyadic_stops n hw).1
  have hz := (S.act_range w (show (0:ℝ) ∈ Set.Icc (0:ℝ) 1 from ⟨le_rfl,zero_le_one⟩)).1
  have h0 : 0 ≤ (2:ℝ)^n*S.act w 0 := by positivity
  have hr : 0 ≤ (2:ℝ)^n*weight S.factor w :=
    mul_nonneg (by positivity) (weight_pos S.factor_pos w).le
  rw [S.act_affine w x, mul_add, ← mul_assoc]
  unfold leftCell
  exact ⟨(Nat.floor_le h0).trans (le_add_of_nonneg_right (mul_nonneg hr hx.1)),
    by linarith only [Nat.lt_floor_add_one ((2:ℝ)^n*S.act w 0),
      mul_le_of_le_one_right hr hx.2, ha]⟩

theorem neighbor_of (hw : w ∈ S.crossing n) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    ⌊2^n*S.act w x⌋₊ ∈ neighbors (S.leftCell n w) := by
  obtain ⟨hl,hr⟩ := within hw hx
  have h1 := Nat.le_floor hl
  have h2 : ⌊2^n*S.act w x⌋₊ < S.leftCell n w+2 := by
    apply (Nat.cast_lt (α:=ℝ)).mp
    rw [Nat.cast_add, Nat.cast_ofNat]
    exact (Nat.floor_le ((Nat.cast_nonneg _).trans hl)).trans_lt hr
  simp only [neighbors, mem_insert, mem_singleton]
  omega

theorem origin_of (hw : w ∈ S.crossing n) (hx : x ∈ Set.Icc (0:ℝ) 1) (m : ℕ) :
    S.leftCell n w ∈ origins m ⌊2^(n+m)*S.act w x⌋₊ := by
  obtain ⟨hl,hr⟩ := within hw hx
  let i := S.leftCell n w
  let j := ⌊2^(n+m)*S.act w x⌋₊
  have hp : (0:ℝ)<2^m := by positivity
  have h1 : i*2^m ≤ j := by
    refine Nat.le_floor ?_
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add, mul_right_comm]
    simpa only [mul_right_comm] using mul_le_mul_of_nonneg_right hl hp.le
  have h2 : (j:ℝ) < (i+2:ℝ) * 2^m := by
    refine (Nat.floor_le (show 0 ≤ (2:ℝ)^(n+m)*S.act w x from
      mul_nonneg (by positivity) (S.act_range w hx).1)).trans_lt ?_
    rw [pow_add, mul_right_comm]
    exact mul_lt_mul_of_pos_right hr hp
  have h3 : i ≤ ⌊(j:ℝ)/2^m⌋₊ := by
    apply Nat.le_floor
    rw [le_div_iff₀ hp]
    exact_mod_cast h1
  have h4 : ⌊(j:ℝ)/2^m⌋₊ < i + 2 := by
    apply (Nat.cast_lt (α:=ℝ)).mp
    rw [Nat.cast_add, Nat.cast_ofNat]
    exact (Nat.floor_le (by positivity)).trans_lt ((div_lt_iff₀ hp).mpr h2)
  change i ∈ ({⌊(j:ℝ)/2^m⌋₊-1,⌊(j:ℝ)/2^m⌋₊}:Finset ℕ)
  simp only [mem_insert, mem_singleton]
  omega

theorem source_cell_of (hw : w ∈ S.crossing n) (hx : x ∈ Set.Icc (0:ℝ) 1) (m : ℕ) :
    ⌊2^m*x⌋₊ ∈ S.preCells w n m ⌊2^(n+m)*S.act w x⌋₊ := by
  let δ := (2:ℝ)^n*weight S.factor w
  let y := (2:ℝ)^(n+m)*S.act w 0
  let z := (2:ℝ)^m*x
  have hd : 0 < δ := mul_pos (by positivity) (weight_pos S.factor_pos w)
  have hz : 0 ≤ z := mul_nonneg (by positivity) hx.1
  have he : (2:ℝ)^(n+m)*S.act w x = y+z*δ := by
    rw [S.act_affine w x]
    unfold y z δ
    rw [pow_add]
    ring
  have h0 : 0 ≤ y+z*δ := he ▸ mul_nonneg (by positivity) (S.act_range w hx).1
  have hb : 1 ≤ (S.b : ℝ)*δ := by
    unfold δ
    rw [← mul_assoc]
    exact (S.dyadic_stops n hw).2
  rw [he]
  let a := ((⌊y+z*δ⌋₊:ℝ)-y)/δ
  have ha : a ≤ z := (div_le_iff₀ hd).mpr (by linarith only [Nat.floor_le h0])
  have hgap : z - (S.b:ℝ) ≤ a := by
    rw [show a = _ from rfl, le_div_iff₀ hd, sub_mul]
    linarith only [hb, Nat.lt_floor_add_one (y+z*δ)]
  refine mem_Ico.mpr ⟨Nat.floor_mono ha, ?_⟩
  apply (Nat.cast_lt (α:=ℝ)).mp
  simp only [Nat.cast_add, Nat.cast_one]
  linarith only [Nat.floor_le hz, Nat.lt_floor_add_one a, hgap]

end WeightedSpectrum.Four.System
