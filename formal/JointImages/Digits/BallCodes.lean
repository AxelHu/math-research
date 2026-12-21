import JointImages.Digits.Coordinates

/-!
# A uniform bound on the number of assignments in any output ball

Store the inactive digits and, for each selected column, one integer bin
of the rescaled output coordinate. The resulting code is injective on the
event. Only its alphabet size uses the operator norm.
-/

open Finset
noncomputable section
namespace JointImages.Digits

def bins (t : ℝ) : ℕ := ⌊2 * t⌋₊ + 1

def bin {δ t x : ℝ} (hδ : 0 < δ) (hx : |x| ≤ t * δ) : Fin (bins t) :=
  ⟨⌊x / δ + t⌋₊, Nat.lt_succ_of_le (Nat.floor_mono (by
    have he := (div_le_iff₀ hδ).mpr ((le_abs_self x).trans hx)
    linarith))⟩

theorem bin_gap {δ t x z : ℝ} {hδ : 0 < δ} {hx : |x| ≤ t * δ} {hz : |z| ≤ t * δ}
    (he : bin hδ hx = bin hδ hz) : |x - z| < δ := by
  have h : ⌊x / δ + t⌋₊ = ⌊z / δ + t⌋₊ := congrArg Fin.val he
  have h0 {y : ℝ} (hy : |y| ≤ t * δ) : 0 ≤ y / δ + t := by
    have hu := (le_div_iff₀ hδ).mpr (by
      rw [neg_mul]
      exact (abs_le.mp hy).1 : -t * δ ≤ y)
    linarith
  have h1 := Nat.floor_le (h0 hx)
  have h2 := Nat.lt_floor_add_one (x / δ + t)
  rw [h] at h1 h2
  have h3 := Nat.floor_le (h0 hz)
  have h4 := Nat.lt_floor_add_one (z / δ + t)
  have hb : |x / δ - z / δ| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  rwa [← sub_div, abs_div, abs_of_pos hδ, div_lt_iff₀ hδ, one_mul] at hb

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {v : I → E} {A : Finset ℝ}

def hits (v : I → E) (A : Finset ℝ) (y : E) (r : ℝ) : Finset (I → ↥A) :=
  univ.filter fun x => ‖value v x - y‖ ≤ r

namespace Frame

def cost (F : Frame v) (C : ℝ) : ℕ := bins (‖F.read‖ * C) ^ imageRank v

theorem ball_count (F : Frame v) (C : ℝ) {δ : ℝ} (hδ : 0 < δ) (hs : Separated δ A)
    (y : E) :
    (hits v A y (C * δ)).card ≤ A.card ^ (Fintype.card I - imageRank v) * F.cost C := by
  let T := hits v A y (C * δ)
  let t := ‖F.read‖ * C
  let pos := fun (x : ↥T) (j : ↥F.active) => F.read (value v x.val - y) j
  have hpos (x : ↥T) (j : ↥F.active) : |pos x j| ≤ t * δ := by
    rw [← Real.norm_eq_abs]
    refine (norm_le_pi_norm (F.read (value v x.val - y)) j).trans ?_
    unfold t
    rw [mul_assoc]
    exact F.read.le_opNorm_of_le (mem_filter.mp x.property).2
  let code : ↥T → ({i : I // i ∉ F.active} → ↥A) × (↥F.active → Fin (bins t)) :=
    fun x => (fun i => x.val i.val, fun j => bin hδ (hpos x j))
  have hinj : Function.Injective code := by
    intro x z he
    have hfix (i : I) (hi : i ∉ F.active) : x.val i = z.val i :=
      congrFun (congrArg Prod.fst he) ⟨i, hi⟩
    refine Subtype.ext (funext fun i => ?_)
    by_cases hi : i ∈ F.active
    · let j : ↥F.active := ⟨i, hi⟩
      have he' : bin hδ (hpos x j) = bin hδ (hpos z j) :=
        congrFun (congrArg Prod.snd he) j
      have hl := bin_gap he'
      unfold pos at hl
      rw [map_sub, map_sub, Pi.sub_apply, Pi.sub_apply, sub_sub_sub_cancel_right,
        F.read_diff _ _ hfix] at hl
      exact Subtype.ext (by
        by_contra hn
        exact hl.not_ge (hs _ (x.val i).property _ (z.val i).property hn))
    · exact hfix i hi
  have hc := Fintype.card_le_of_injective code hinj
  rw [Fintype.card_coe, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
    Fintype.card_subtype_compl (fun i => i ∈ F.active)] at hc
  simpa only [Fintype.card_coe, Fintype.card_fin, F.size, cost] using hc

end Frame
end JointImages.Digits
