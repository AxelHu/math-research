import CutOverlaps.PlaceSelectComplexLayer
import CutOverlaps.PlaceSelectComplexRich
import CutOverlaps.PlaceSelectMoves

noncomputable section
open Set Filter Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect

open scoped ComplexConjugate
namespace Twist

variable {G : Finset Mat} {A B C P : Mat} {a b : ℂ}

/-- A proximal word with nonreal eigenvalue ratio, and a second
word moving its two eigenlines away from this pair. -/
def Bright (G : Finset Mat) : Prop :=
  ∃ A ∈ words G, ∃ B ∈ words G, ∃ P : Mat, P.det ≠ 0 ∧
    ∃ a b : ℂ, ‖b‖ < ‖a‖ ∧ (a/b).im ≠ 0 ∧ P⁻¹ * A * P = diag2 a b ∧
      ∀ i j, (P⁻¹ * B * P) i j ≠ 0

theorem Bright.dense (f : Bright G) : DensePair G := by
  obtain ⟨A,x,B,y,P,p,a,b,k,_,d,g⟩ := f
  exact ⟨A,x,B,y,P,p,a,b,k,d,g⟩

theorem bright_of_moves (ha : A ∈ words G) (hb : B ∈ words G) (hc : C ∈ words G)
    (p : P.det ≠ 0) (small : ‖b‖ < ‖a‖) (nr : (a/b).im ≠ 0) (e : P⁻¹ * A * P = diag2 a b)
    (x : ∀ i, (P⁻¹ * B * P) i 0 ≠ 0) (y : ∀ j, (P⁻¹ * C * P) 0 j ≠ 0) :
    Bright G := by
  have h : ∀ᶠ m : ℕ in atTop, ∀ i j,
      ((P⁻¹ * B * P) * diag2 (a^m) (b^m) * (P⁻¹ * C * P)) i j ≠ 0 := by
    exact eventually_all.mpr fun i => eventually_all.mpr fun j =>
      off_axis small _ _ i j (x i) (y j)
  obtain ⟨m,hm⟩ := h.exists
  refine ⟨A,ha,B*A^m*C,mul_mem (mul_mem hb (pow_mem ha m)) hc,P,p,a,b,small,nr,e,?_⟩
  rw [← diag_exponents p e] at hm
  simpa only [mul_assoc,coadj_assoc p] using hm

theorem packet_change (p : P.det ≠ 0) (e : P⁻¹ * A * P = diag2 a b)
    (B : Mat) (k i j : ℕ) :
    P * packet (diag2 a b) (P⁻¹*B*P) k i j * P⁻¹ = packet A B k i j := by
  have h (n : ℕ) : diag2 a b ^ n = P⁻¹ * A^n * P := by
    rw [diag_pow,diag_exponents p e]
  simp only [packet,h,mul_assoc,coadj_assoc p,coadj p,mul_one]

theorem Bright.rich (ok : ∀ X ∈ G, Signed X) (f : Bright G) :
    ∃ n, Rich (↑(Layer G n) : Set Mat) := by
  obtain ⟨A,x,B,y,P,p,a,b,k,nr,d,f⟩ := f
  obtain ⟨m,hx⟩ := find_layer x
  obtain ⟨n,hy⟩ := find_layer y
  have ab := mul_ne_zero_iff.mp ((diag_det p d).symm ▸ (Signed.word ok x).ne)
  have gt : 1 < ‖a/b‖ := by
    rw [norm_div,lt_div_iff₀ (norm_pos_iff.mpr ab.2),one_mul]
    exact k
  have u : (P⁻¹*B*P).det ≠ 0 := by rw [coord_det p]; exact (Signed.word ok y).ne
  refine ⟨m*54+3*n,(packet_rich ab.1 ab.2 gt nr f u).moved p (adj_ne p) ?_⟩
  rintro _ ⟨l,hl,i,hi,j,hj,rfl⟩
  rw [packet_change p d]
  exact packet_layer hx hy hl hi hj

end Twist

end CutOverlaps.PlaceSelect
