module

public import PriceDescent.Detection
public import PriceWitt.Weights

/-! Product certificates on independent axes. Observation maps may be
arbitrary away from the axes that occur in the certificate. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Polar

open AddMonoidAlgebra Finset
open PhasePrices.Witt

variable {R K : Type*} [CommRing R] [Field K] [Fintype K]
variable {G : Type*} [AddCommGroup G] {I : Type*} [Fintype I]

/-- An unnormalized table expanded in the point basis. -/
theorem push_points (u : K →+ G) (x : Table R K) :
    push R u x = ∑ t : K, x.coeff t • pt R (u t) := by
  classical
  induction x using table_ind with
  | point v =>
    rw [push_pt]
    simp [pt,Finsupp.single_apply]
  | add a b ha hb =>
    simp only [map_add,ha,hb,coeff_add,_root_.add_apply,add_smul,sum_add_distrib]
  | smul c a ha =>
    simp only [push_scale,ha,Finset.smul_sum,coeff_smul,_root_.smul_apply,smul_eq_mul,smul_smul]

omit [Fintype I] in
theorem pt_total (R : Type*) [CommRing R] (v : I → G) (s : Finset I) :
    ∏ i ∈ s, pt R (v i) = pt R (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [prod_insert hi,sum_insert hi,pt_sum,ih]

/-- On the axes the test polynomial can be evaluated as an ordinary sum,
without any injectivity hypothesis on the parameterization. -/
theorem pairing_axes [DecidableEq I] (e : R →+* K) (u : I → K →+ G)
    (x : I → Table R K) (f : G → K) :
    pairing e f (∏ i, push R (u i) (x i)) =
      ∑ v : I → K, (∏ i, e ((x i).coeff (v i))) * f (∑ i, u i (v i)) := by
  simp_rw [push_points]
  rw [Fintype.prod_sum (κ := fun _ : I => K),map_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [Finset.prod_smul,pt_total,pairing_scale,pairing_pt,map_prod]

omit [Fintype I] in
theorem product_aug (s : Finset I) (x : I → Table R G)
    (hx : ∀ i, x i ∈ aug R G) :
    ∏ i ∈ s, x i ∈ aug R G ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [prod_insert hi,card_insert_of_notMem hi,pow_succ']
    exact Ideal.mul_mem_mul (hx i) ih

variable {p : ℕ} [hp : Fact p.Prime]
local notation "O" => WittVector p K
local notation "ρ" => WittVector.constantCoeff (p := p) (R := K)

/-- Each active coordinate carries one Frobenius weight. -/
def blockTable (p : ℕ) [Fact p.Prime] (u : I → K →+ G) (w : I → ℕ) :
    Table (WittVector p K) G :=
  ∏ i, push (WittVector p K) (u i) (Witt.theta p K (p ^ w i))

theorem blockTable_mem (u : I → K →+ G) (w : I → ℕ) :
    blockTable p u w ∈ aug O G ^ Fintype.card I :=
  product_aug univ _ (fun i => push_aug (u i) (Witt.theta_mem _ _ _))

theorem blockTable_vanish (u : I → K →+ G) (w : I → ℕ) (f : G → K)
    (hf : ∀ v : I → K, f (∑ i, u i (v i)) = 0) :
    pairing ρ f (blockTable p u w) = 0 := by
  classical
  rw [blockTable,pairing_axes]
  exact sum_eq_zero fun v _ => by rw [hf,mul_zero]

/-- Every factor has moment -1 for the unnormalized eigenvectors. -/
theorem blockTable_detect (u : I → K →+ G) (w : I → ℕ) (f : G → K)
    (hw : ∀ i, p ^ w i < Fintype.card K)
    (hf : ∀ v : I → K, f (∑ i, u i (v i)) = ∏ i, v i ^ (p ^ w i)) :
    pairing ρ f (blockTable p u w) = (-1 : K) ^ Fintype.card I := by
  classical
  have h : ∏ i, moment (p ^ w i) (Witt.theta p K (p ^ w i)) = (-1 : K)^Fintype.card I := by
    simp_rw [show ∀ i, moment (p ^ w i) (Witt.theta p K (p ^ w i)) = -1 from
      fun i => (theta_moment_le (pow_pos hp.out.pos _) (hw i) le_rfl).trans (ite_eq_left rfl)]
    rw [prod_const,card_univ]
  rw [blockTable,pairing_axes,← h]
  unfold moment
  rw [Fintype.prod_sum (κ := fun _ : I => K)]
  refine sum_congr rfl fun v _ => ?_
  rw [hf,prod_mul_distrib]

/-- The push of a product depends only on the scalar restrictions of the
observation to these axes. -/
theorem blockTable_push (u : I → K →+ G) (w : I → ℕ)
    (L : G →+ K) (c : I → K) (hL : ∀ i, L.comp (u i) = Witt.scale (c i)) :
    push O L (blockTable p u w) =
      WittVector.teichmuller p (∏ i, c i ^ (p ^ w i)) •
        ∏ i, Witt.theta p K (p ^ w i) := by
  simp only [blockTable,map_prod,push_push,hL,Witt.eigen (pow_pos hp.out.pos _),
    Finset.prod_smul,map_pow]

end PhasePrices.Polar
