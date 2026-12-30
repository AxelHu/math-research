module

public import PricePolar.Pullback

/-! Independent slots, affine changes of variables, and direction choices for a mixed row. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Polar

open AddMonoidAlgebra

variable {p : ℕ} [hp : Fact p.Prime]
variable {G : Type*} [AddCommGroup G] [Module (ZMod p) G]
variable {ι κ : Type*} [Fintype ι] [Fintype κ]


def signal (v : κ → ZMod p) : G →+ (κ → G) :=
  AddMonoidHom.mk' (fun t i => v i • t) (by intro a b; funext i; simp [smul_add])

def row (a : κ → ZMod p) : (κ → G) →+ G :=
  AddMonoidHom.mk' (fun x => ∑ i, a i • x i)
    (by intro a b; simp [smul_add,Finset.sum_add_distrib])

def rowPairing (a b : κ → ZMod p) : ZMod p := ∑ i, a i * b i

theorem row_signal (a b : κ → ZMod p) (x : G) :
    row a (signal b x) = rowPairing a b • x := by
  change (∑ i, a i • b i • x) = (∑ i, a i * b i) • x
  simp only [Finset.sum_smul,mul_smul]

def multi (L : G →ₗ[ZMod p] ZMod p) : (κ → G) →+ (κ → ZMod p) :=
  AddMonoidHom.mk' (fun x i => L (x i)) (by intro a b; funext i; simp)

def packet (f : κ → G → UnitAddCircle) (x : κ → G) :=
  ∑ i, f i (x i)

def moved (M : κ → κ → ZMod p) (g : κ → G → UnitAddCircle) (x : κ → G) :=
  ∑ j, g j (row (M j) x)

omit [Fintype κ] in
theorem project_signals (L : ι → G →ₗ[ZMod p] ZMod p)
    (f : (κ → G) → UnitAddCircle) (h : Local (fun i => multi (L i)) f)
    {d : ℕ} (v : Fin d → κ → ZMod p) :
    Local (fun i => axes d (L i).toAddMonoidHom)
      (fun x : Fin d → G => dd d f (fun k => signal (v k) (x k))) := by
  apply dd_local _ _ _ (fun _ k z i => v k i * z) _ _ h
  intro i k x
  funext j
  change L i (v k j • x) = v k j * L i x
  rw [map_smul,smul_eq_mul]

theorem packet_zero (f : κ → G → UnitAddCircle)
    (v : Fin 3 → κ → ZMod p) (hv : ∀ i, ∃ k, v k i = 0) (x : Fin 3 → G) :
    dd 3 (packet f) (fun k => signal (v k) (x k)) = 0 := by
  let π (i : κ) : (κ → G) →+ G := AddMonoidHom.mk' (fun t => t i) (fun _ _ => rfl)
  have he : packet f = fun t => ∑ i, (f i ∘ π i) t := rfl
  rw [he,dd_sum (fun i => f i ∘ π i)]
  apply Finset.sum_eq_zero
  intro i _
  obtain ⟨k,hk⟩ := hv i
  rw [dd_pullback]
  apply dd_vanish
  exact ⟨k,show v k i • x k = 0 by rw [hk,zero_smul]⟩

theorem moved_focus (M : κ → κ → ZMod p) (g : κ → G → UnitAddCircle)
    (v : Fin 3 → κ → ZMod p) (j : κ)
    (hj : ∀ k, rowPairing (M j) (v k) = 1)
    (hz : ∀ i, i ≠ j → ∃ k, rowPairing (M i) (v k) = 0) (x : Fin 3 → G) :
    dd 3 (moved M g) (fun k => signal (v k) (x k)) = dd 3 (g j) x := by
  have he : moved M g = fun t => ∑ i, (g i ∘ row (M i)) t := rfl
  rw [he,dd_sum (fun i => g i ∘ row (M i)),Finset.sum_eq_single j]
  · simp only [dd_pullback,row_signal,hj,one_smul]
  · intro i _ hi
    rw [dd_pullback]
    apply dd_vanish
    obtain ⟨k,hk⟩ := hz i hi
    exact ⟨k,by rw [row_signal,hk,zero_smul]⟩
  · simp

end PhasePrices.Polar
