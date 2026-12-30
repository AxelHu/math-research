module

public import PriceDepth.Carry

/-! Spending exactly one carry while keeping the weighted projections fixed. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Depth

open PhasePrices.Fiber Finset PhasePrices.Spectrum PhasePrices.Polar AddMonoidAlgebra

variable {p a m n r : ℕ} [hp : Fact p.Prime] [NeZero a]
variable {K : Type*} [Field K] [Fintype K] [CharP K p]
variable {V : Type*} [AddCommGroup V] [Module K V]
local notation "O" => WittVector p K
local notation "χ" => WittVector.teichmuller p
variable {X Y B : Paint (Fin m) a} {f g : Fin m → Table (WittVector p K) V}
variable {M N : Marks a} {x : Table (WittVector p K) V}
variable {b l : ℕ}
local notation "G" => Fin m → V
local notation "H" => Fin m → K
local notation "F" => Gen p K (V:=V) (a:=a)
variable {ι : Type*} (L : ι → V →ₗ[K] K)
local notation "A" => rays p a K V
local notation "D" => Products.columns (rays p a K V) m
local notation "E" => Products.columns (Products.columns (rays p a K V) m) b
variable {t : Tags (Fin m) K} {τ : Tags (Fin b × Fin m) K}
variable {u : Table (WittVector p K) (Fin m → V)}
variable {w : Table (WittVector p K) (Fin b → Fin m → V)}
variable {c : Fin m} {i j : Fin a}


theorem swap_gen (ha : Fintype.card K = p^a)
    {R : Paint (Fin m) a} (hu : (D).holds (R + dye c (mark i 1)) u) :
    (D).holds (R + dye c (mark (i-1) p)) (Witt.carry p K • u) := by
  obtain ⟨f,rfl,hf⟩ := hu
  have h : Colored F (R + dye c (mark i 1)) f := hf
  obtain ⟨y,z,rfl,hy,hz⟩ := h.cut rfl
  obtain ⟨ez,hx⟩ := colored_here hz
  refine ⟨y * here c (Witt.carry p K • z c),?_,color_mul hy (here_colored
    (color_carry ha hx.single))⟩
  rw [box_mul,box_mul,here_box,push_scale,mul_smul_comm]
  conv => lhs; rw [ez,here_box]

theorem paid_term (ha : Fintype.card K = p^a)
    {T : Paint (Fin m) a} (hu : (D).holds X u)
    (hc : Covers p X (T + dye c (mark i 1))) :
    ∃ Y, (D).holds Y (Witt.carry p K • u) ∧ len Y = len X + (p-1) ∧
      Covers p Y (T + dye c (mark (i-1) p)) := by
  obtain ⟨j,R,rfl,hr⟩ := open_color hc
  refine ⟨_,swap_gen ha hu,?_,hr⟩
  simp only [len_add,len_dye,size_mark]
  have := hp.out.one_lt
  omega

end PhasePrices.Depth
