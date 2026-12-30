module

public import PriceFiber.Eigen

/-! The weight line of a word, with the unit at an empty letter. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Fiber

open Finset PhasePrices.Spectrum PhasePrices.Polar AddMonoidAlgebra

variable {p a m n r : ℕ} [hp : Fact p.Prime] [NeZero a]
variable {K : Type*} [Field K] [Fintype K]
variable {V : Type*} [AddCommGroup V] [Module K V]
local notation "O" => WittVector p K
local notation "χ" => WittVector.teichmuller p
variable {X Y B : Paint (Fin m) a} {f g : Fin m → Table (WittVector p K) V}
variable {M N : Marks a} {x : Table (WittVector p K) V}

def basis (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [Fintype K] (N : Marks a) :
    Table (WittVector p K) K :=
  if size N = 0 then 1 else Witt.theta p K (value p N 0)

theorem above_pow (ha : Fintype.card K = p^a) (h : Above p M N) (b : K) :
    χ b ^ value p M 0 = χ b ^ value p N 0 := by
  by_cases hn : size N = 0
  · rw [eq_zero_of_size hn,eq_zero_of_size (h.empty hn)]
  have h0 : 0 < value p N 0 :=
    lt_of_lt_of_le (Nat.pos_of_ne_zero hn) (value_ge hp.out.pos _ _)
  have hh := (Witt.ExponentsEq.iff_pos ha h0).mpr
    ⟨h0.trans_le (h.bound 0),h0,h.same.symm⟩
  rw [← map_pow,← map_pow,hh b]

theorem word_image (ha : Fintype.card K = p^a) (L : V →ₗ[K] K)
    (hw : Word (Gen p K (V:=V)) M x) (h : Above p M N) :
    ∃ b : O, push O L.toAddMonoidHom x = b • basis p K N := by
  by_cases hn : size N = 0
  · exact ⟨1,by rw [hw.empty (h.empty hn),map_one,basis,ite_eq_left hn,one_smul]⟩
  have hn' := Nat.pos_of_ne_zero hn
  rw [basis,ite_eq_right hn]
  refine Witt.eigen_line (hn'.trans_le (value_ge hp.out.pos N 0))
    (push_aug _ (word_aug hw (h.pos hp.out.one_lt hn'))) ?_
  intro b
  rw [word_scale L b hw, above_pow ha h b]

end PhasePrices.Fiber
