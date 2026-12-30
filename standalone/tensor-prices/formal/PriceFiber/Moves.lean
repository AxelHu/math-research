module

public import PriceFiber.Dyed

/-! Every allowed exchange is the image of a balanced relation on the required slots. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Fiber

open Finset PhasePrices.Spectrum PhasePrices.Polar AddMonoidAlgebra

variable {p a m n r : ℕ} [hp : Fact p.Prime] [NeZero a]
variable {K : Type*} [Field K] [Fintype K] [CharP K p]
variable {V : Type*} [AddCommGroup V] [Module K V]
local notation "O" => WittVector p K
local notation "χ" => WittVector.teichmuller p
variable {X Y B : Paint (Fin m) a} {f g : Fin m → Table (WittVector p K) V}
variable {M N : Marks a} {x : Table (WittVector p K) V}
variable {ι : Type*} (L : ι → V →ₗ[K] K)
variable {S : Fin n → Paint (Fin m) a}
local notation "G" => Fin m → V
local notation "H" => Fin m → K
local notation "F" => Gen p K (V:=V) (a:=a)
variable {l : ℕ} {P : Table (WittVector p K) (Fin (r+1) → Fin m → K)}

theorem change_color (ha : Fintype.card K = p^a)
    {T : Paint (Fin m) a} {D : Marks a} {i : Fin a} {c d : Fin m}
    (hd : Above p D (mark i 1)) (ht : r+1 ≤ len T + 2)
    (hf : Colored F (T + dye c (mark i 1) + dye d D) f)
    (hl : l ≤ len (T + dye c (mark i 1) + dye d D))
    (hy : ∀ g : Fin m → Table O V, Colored F (T + dye c D + dye d (mark i 1)) g →
      Lifts l (readings L m) P (box g)) :
    Lifts l (readings L m) P (box f) := by
  obtain ⟨u,v,rfl,hu,hv⟩ := hf.cut (add_assoc _ _ _)
  obtain ⟨w,z,rfl,hw,hz⟩ := hv.cut rfl
  obtain ⟨ew,hx⟩ := colored_here hw
  obtain ⟨ez,hy'⟩ := colored_here hz
  let g := u * (here c (z d) * here d (w c))
  have hg : Colored F (T + dye c D + dye d (mark i 1)) g := by
    rw [add_assoc]
    exact color_mul hu (color_mul (here_colored hy') (here_colored hx))
  let B := T + dye c (mark i 1) + dye d (mark i 1)
  have he : r < len B := by
    simp only [B,len_add,len_dye,size_mark]
    omega
  obtain ⟨S,hs,hs'⟩ := slots he
  have lift₁ := colored_lift L ha hs' hf hl (by
    rw [← hs]
    exact covers_add (covers_self p _) (dye_covers d hd))
  have hl' : l ≤ len (T + dye c D + dye d (mark i 1)) := by
    simp only [len_add,len_dye] at hl ⊢
    omega
  have lift₂ := colored_lift L ha hs' hg hl' (by
    rw [← hs]
    exact covers_add (covers_add (covers_self p _) (dye_covers c hd)) (covers_self p _))
  refine (lift₁.sub lift₂).change ?_ (target_faithful hs') (hy _ hg)
  intro j
  unfold g
  conv => lhs; rw [box_mul,map_mul]
  conv => rhs; rw [box_mul,map_mul]
  apply congrArg (_ * ·)
  conv => lhs; rw [ew,ez]
  exact dye_equal L ha hx hy' hd c d j

theorem move_lift (ha : Fintype.card K = p^a) (h : Moves p r X Y)
    (hf : Colored F X f) (hl : l ≤ len X)
    (hy : ∀ g : Fin m → Table O V, Colored F Y g → Lifts l (readings L m) P (box g)) :
    Lifts l (readings L m) P (box f) := by
  induction h generalizing f with
  | refl => exact hy f hf
  | step _ _ _ _ _ hd ht _ ih =>
    exact change_color L ha hd ht hf hl (fun _ h => ih h (by
      simp only [len_add,len_dye] at hl ⊢
      omega) hy)

end PhasePrices.Fiber
