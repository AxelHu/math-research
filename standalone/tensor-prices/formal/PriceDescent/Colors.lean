module

public import PriceDescent.Path

/-! A two-color exchange in the group ring. A set of x-axes can
be exchanged with one y-axis provided their total weight agrees
as a power map on the field. This includes splitting q into powers
of p and exchanging them with a single weight-one digit. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Polar

open Finset
variable {K I : Type*} [Field K] [Fintype I]

/-- Simultaneous use of the same linear form on the two colors. -/
def twoReadout (c : I → K) : (I → K) × (I → K) →+ K × K :=
  (formOf c).prodMap (formOf c)

variable [DecidableEq I]

/-- Axes with index in s use the second color. -/
def colorAxis (s : Finset I) (i : I) : K →+ (I → K) × (I → K) :=
  let e := AddMonoidHom.single (fun _ : I => K) i
  if i ∈ s then (AddMonoidHom.inr _ _).comp e else (AddMonoidHom.inl _ _).comp e

def colorOut (K : Type*) [Field K] (s : Finset I) (i : I) : K →+ K × K :=
  if i ∈ s then AddMonoidHom.inr _ _ else AddMonoidHom.inl _ _

theorem twoReadout_axis (c : I → K) (s : Finset I) (i : I) :
    (twoReadout c).comp (colorAxis s i) = (colorOut K s i).comp (Witt.scale (c i)) := by
  ext z <;> by_cases hi : i ∈ s <;>
    simp [twoReadout,colorAxis,colorOut,hi] <;>
    exact DFunLike.congr_fun (formOf_single c i) z

variable {p : ℕ} [hp : Fact p.Prime] [Fintype K]
local notation "O" => WittVector p K
local notation "χ" => WittVector.teichmuller p (R := K)

theorem color_projection (c : I → K) (w : I → ℕ) (s : Finset I) :
    push O (twoReadout c) (blockTable p (colorAxis s) w) =
      χ (∏ i, c i ^ (p ^ w i)) • ∏ i, push O (colorOut K s i) (Witt.theta p K (p ^ w i)) := by
  simp only [blockTable,map_prod,push_push,twoReadout_axis]
  simp only [← push_push,Witt.eigen (pow_pos hp.out.pos _),push_scale,prod_smul,map_pow]

omit [DecidableEq I] [Fintype I] in
theorem theta_collapse (w : I → ℕ) (s : Finset I) (hs : s.Nonempty) (k : ℕ)
    (he : Witt.ExponentsEq K (∑ i ∈ s, p ^ w i) (p ^ k)) :
    ∃ d : O, (∏ i ∈ s, Witt.theta p K (p ^ w i)) = d • Witt.theta p K (p ^ k) := by
  refine Witt.eigen_line (pow_pos hp.out.pos _) ?_ ?_
  · have hx := product_aug s (fun i => Witt.theta p K (p ^ w i))
      (fun _ => Witt.theta_mem p K _)
    exact Ideal.pow_le_self (card_pos.mpr hs).ne' hx
  · intro z
    simp only [map_prod,Witt.eigen (pow_pos hp.out.pos _),prod_smul,prod_pow_eq_pow_sum]
    rw [← map_pow,← map_pow,he z]

/-- An exchange lemma in a commutative monoid. The terms outside the
exchanged axes are common to the two sides. -/
theorem exchange_products {M : Type*} [CommMonoid M]
    (f g : I → M) (s : Finset I) (j : I) (hj : j ∉ s)
    (hs : (∏ i ∈ s, f i) * g j = (∏ i ∈ s, g i) * f j) :
    (∏ i, if i ∈ ({j} : Finset I) then g i else f i) =
      ∏ i, if i ∈ s then g i else f i := by
  have hj' : j ∈ sᶜ := mem_compl.mpr hj
  rw [← prod_mul_prod_compl s,← prod_mul_prod_compl s (fun i => if i ∈ s then g i else f i),
    ← mul_prod_erase _ _ hj',← mul_prod_erase _ (fun i => if i ∈ s then g i else f i) hj']
  have hfst : (∏ i ∈ s, if i ∈ ({j} : Finset I) then g i else f i) = ∏ i ∈ s, f i :=
    prod_congr rfl fun i hi => ite_eq_right fun h => hj ((show i = j from mem_singleton.mp h) ▸ hi)
  have hlst : (∏ i ∈ s, if i ∈ s then g i else f i) = ∏ i ∈ s, g i :=
    prod_congr rfl fun _ hi => ite_eq_left hi
  rw [hfst,hlst,ite_eq_left (mem_singleton_self j),ite_eq_right hj,
    ← mul_assoc,← mul_assoc,hs]
  congr 1
  refine prod_congr rfl fun i hi => ?_
  obtain ⟨hne,hm⟩ := mem_erase.mp hi
  rw [ite_eq_right (mt mem_singleton.mp hne),ite_eq_right (mem_compl.mp hm)]

theorem color_exchange (w : I → ℕ) (s : Finset I) (j : I) (hs : s.Nonempty)
    (hj : j ∉ s) (he : Witt.ExponentsEq K (∑ i ∈ s, p ^ w i) (p ^ w j)) :
    (∏ i, push O (colorOut K {j} i) (Witt.theta p K (p ^ w i))) =
      ∏ i, push O (colorOut K s i) (Witt.theta p K (p ^ w i)) := by
  obtain ⟨d,hd⟩ := theta_collapse w s hs _ he
  have hout (t : Finset I) (i : I) :
      push O (colorOut K t i) (Witt.theta p K (p ^ w i)) =
        if i ∈ t then push O (AddMonoidHom.inr K K) (Witt.theta p K (p ^ w i))
        else push O (AddMonoidHom.inl K K) (Witt.theta p K (p ^ w i)) := by
    unfold colorOut
    split <;> rfl
  simp only [hout]
  refine exchange_products (fun i => push O (AddMonoidHom.inl K K) (Witt.theta p K (p ^ w i)))
    (fun i => push O (AddMonoidHom.inr K K) (Witt.theta p K (p ^ w i))) s j hj ?_
  rw [← map_prod,← map_prod,hd,push_scale,push_scale,smul_mul_assoc,smul_mul_assoc,
    mul_comm (push O (AddMonoidHom.inl K K) _)]

def colorTable (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [Fintype K]
    (w : I → ℕ) (s : Finset I) (j : I) :
    Table (WittVector p K) ((I → K) × (I → K)) :=
  blockTable p (colorAxis {j}) w - blockTable p (colorAxis s) w

theorem colorTable_mem (w : I → ℕ) (s : Finset I) (j : I) :
    colorTable p K w s j ∈ aug O ((I → K) × (I → K)) ^ Fintype.card I :=
  Ideal.sub_mem _ (blockTable_mem _ _) (blockTable_mem _ _)

theorem colorTable_balanced (c : I → K) (w : I → ℕ) (s : Finset I) (j : I)
    (hs : s.Nonempty) (hj : j ∉ s)
    (he : Witt.ExponentsEq K (∑ i ∈ s, p ^ w i) (p ^ w j)) :
    push O (twoReadout c) (colorTable p K w s j) = 0 := by
  rw [colorTable,map_sub,color_projection,color_projection,color_exchange w s j hs hj he,
    sub_self]

end PhasePrices.Polar
