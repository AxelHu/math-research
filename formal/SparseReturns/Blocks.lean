import SparseReturns.FullOrbit

/-!
# Charging an adaptive long label to short binary blocks

The number of blocks may depend on the approximant. For every possible
choice, each fixed block position gives an injection into the double square.
-/

open Real MeasureTheory TwoStrips FibreEntropy

namespace SparseReturns
noncomputable section

variable {b n M L d : ℕ} {x y z T B : ℝ}

theorem cell_blocks
    (h : ∀ s < n, cell L ((L:ℝ)^s*x) = cell L ((L:ℝ)^s*y)) :
    cell (L^n) x = cell (L^n) y := by
  apply cell_eq.mpr
  induction n with
  | zero =>
    have hx := digit_bounds (d := 1) (by decide) x
    have hy := digit_bounds (d := 1) (by decide) y
    rw [pow_zero]
    omega
  | succ n ih =>
    rw [pow_succ, digit_product, digit_product, ih (fun s hs => h s (by omega))]
    rw [Nat.cast_pow, cell_eq.mp (h n (by omega))]

def blockShift (h : n*b < M) (s : Fin n) : Square M :=
  (⟨s.val*b, lt_of_le_of_lt (Nat.mul_le_mul_right b s.isLt.le) h⟩,⟨0,by omega⟩)

theorem block_letter (h : n*b < M) (s : Fin n) (u : Square M) :
    letters (2*M) (2^b) x (shift u (blockShift h s)) =
    cell (2^b) (((2^b:ℕ):ℝ)^s.val * ((scale u:ℝ)*x)) := by
  have he : scale (blockShift h s) = (2^b)^s.val := by
    simp [scale,blockShift, ← pow_mul,mul_comm b]
  unfold letters
  rw [scale_shift,he,Nat.cast_mul,Nat.cast_pow]
  congr 1
  ring

theorem blocks_rich (hT : 100 ≤ T)
    (hd : 0 < d) (hc : d.Coprime 6) (hy : IntegralReal (d*y))
    (hx : d*|x-y| ≤ exp (-5*exp T)) (hn : 0 < n)
    (hL : 4*d ≤ (2^b)^n) (hfit : n*b < side T)
    (hcard : 4 * exp (n*B) ≤ (orbit y (side T)).card) :
    Rich (letters (2*side T) (2^b) x) ((side T:ℝ)^2 * B) := by
  let V := ↥(orbit y (side T))
  have hV : (Fintype.card V : ℝ) = (orbit y (side T)).card := by simp [V]
  have hp : 0 < (Fintype.card V : ℝ) := hV.symm ▸ lt_of_lt_of_le (by positivity) hcard
  letI : Nonempty V := Fintype.card_pos_iff.mp (by exact_mod_cast hp)
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have hr (w : V) : ∃ u : Square (side T), value y u = w.1 := by
    obtain ⟨u,_,hu⟩ := Finset.mem_image.mp w.property
    exact ⟨u,hu⟩
  choose v hv using hr
  have hi : Function.Injective (fun w => value y (v w)) := by
    intro a c he
    exact Subtype.ext ((hv a).symm.trans (he.trans (hv c)))
  apply rich_of_packed (e := fun s u => shift u (blockShift hfit s))
    (p := fun u r => shift u (v r))
    (fun s => shift_injective (blockShift hfit s)) _ (exp_pos (n*B))
  · rw [hV]
    simp only [Square, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]
    nlinarith [mul_le_mul_of_nonneg_left hcard (sq_nonneg (side T:ℝ))]
  · simp only [Square, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, log_exp]
    exact le_of_eq (by ring)
  · apply pack_translates (c := fun u s =>
      letters (2*side T) (2^b) x (shift u (blockShift hfit s))) hc hy hi
    intro u u' he
    apply direct_decode (L := (2^b)^n) hd (by positivity) hy (full_precision hT hd hL hx)
    apply cell_blocks
    intro s hs
    simpa only [block_letter] using congrFun he (⟨s,hs⟩ : Fin n)

end
end SparseReturns
