import PeakCoeff.Escape.Blocks

/-! Exact finite paths of the circle map, with endpoint corrections
which cancel when paths are concatenated. -/

noncomputable section
namespace PeakEscape
open PeakDigits PeakWindow Real Finset

def Walk (s : ℕ) (δ : ℝ) (n : ℕ) (x y v : ℝ) : Prop :=
  ∃ f : ℕ → ℝ, f 0 = -contact s-x ∧ f n = -contact s-y ∧
    (∀ i : ℕ, i<n → (s:ℝ)*f (i+1)+π=f i ∨ (s:ℝ)*f (i+1)+π=f i+2*π) ∧
    total δ n f - (n:ℝ)*mean s δ = v + boundary s δ x - boundary s δ y

namespace Walk
variable {s n m : ℕ} {δ x y z u v : ℝ}

theorem nil (s : ℕ) (δ x : ℝ) : Walk s δ 0 x x 0 :=
  ⟨fun _ => -contact s-x, rfl,rfl,by simp,by simp [total]⟩

theorem one (hs : 3≤s) (δ x : ℝ) (ho : Odd n) :
    Walk s δ n x (gapMap s n x) (reward s δ (gapMap s n x)) :=
  ⟨path s x, path_zero _ _, path_end _ _ ho, fun _ _ => strand_step hs _ _,
    block_sum hs δ x ho⟩

theorem append (h : Walk s δ n x y u) (k : Walk s δ m y z v) :
    Walk s δ (n+m) x z (u+v) := by
  obtain ⟨f,hf,fe,fs,ft⟩ := h
  obtain ⟨g,hg,ge,gs,gt⟩ := k
  let w (i : ℕ) := if i≤n then f i else g (i-n)
  have first (i : ℕ) (hi : i≤n) : w i=f i := if_pos hi
  have last (i : ℕ) : w (n+i)=g i := by
    unfold w
    split_ifs with hi
    · rw [show i=0 by omega, add_zero,fe,hg]
    · rw [Nat.add_sub_cancel_left]
  refine ⟨w,(first 0 (Nat.zero_le _)).trans hf,(last m).trans ge,?_,?_⟩
  · intro i hi
    by_cases hlt : i<n
    · rw [first _ (by omega), first _ (by omega)]
      exact fs i hlt
    · obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hlt)
      subst i
      rw [Nat.add_assoc, last,last]
      exact gs j (by omega)
  · have hw : total δ (n+m) w = total δ n f+total δ m g := by
      unfold total
      rw [sum_range_add]
      congr 1
      · exact sum_congr rfl fun i hi => by rw [first _ (mem_range.mp hi)]
      · exact sum_congr rfl fun i _ => by rw [Nat.add_assoc,last]
    rw [hw,Nat.cast_add]
    linarith only [ft,gt]

theorem closed (h : Walk s δ n x x u) (hs : 3≤s) (hn : 0<n) :
    2*mean s δ+2*u/(n:ℝ) ≤ average s (-angle s+δ) := by
  obtain ⟨f,hf,fe,fs,ft⟩ := h
  have hp : Cycle s n f := ⟨fe.trans hf.symm,fs⟩
  rw [add_sub_cancel_right] at ft
  refine le_trans (le_of_eq ?_) (hp.average_bound hs δ hn)
  rw [←ft]
  field_simp
  ring

end Walk
end PeakEscape
