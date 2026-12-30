module

public import FourClasses.Minimum
public import FourLower.Twist

@[expose] public section

/-! # Exact complex optimum with two quadratic tests -/

noncomputable section
namespace FourClasses

open FourGame FourAnalysis

variable {G : Type*} [AddCommGroup G] {D : Diagonal G} {A : Pairing G}
variable {B : Fin 4 → Pairing G} {q : G × G → Angle}
variable {p t : G → ℂ}

theorem coords (D : Diagonal G) : Coordinates D.u D.v := by
  constructor
  · intro x y h
    have hu : D.u x = D.u y := congrArg Prod.fst h
    have hv : D.v x = D.v y := congrArg Prod.snd h
    exact (decompose D x).symm.trans (by rw [hu,hv,decompose])
  · intro y
    refine ⟨R y.1 + S D y.2,Prod.ext ?_ ?_⟩
    · change D.u (R y.1 + S D y.2) = y.1
      rw [map_add,uR,uS,add_zero]
    · change D.v (R y.1 + S D y.2) = y.2
      rw [map_add,vR,vS,zero_add]

theorem lift_fst (D : Diagonal G) (x : G) : (coords D).lift x = R x :=
  (coords D).1 (Prod.ext (((coords D).first_lift x).trans (uR D x).symm)
    (((coords D).second_lift x).trans (vR D x).symm))

theorem lift_snd (D : Diagonal G) (x : G) : (coords D).symm.lift x = S D x :=
  (coords D).1 (Prod.ext (((coords D).symm.second_lift x).trans (uS D x).symm)
    (((coords D).symm.first_lift x).trans (vS D x).symm))

theorem cross_twist (hq : Refines (D.table B).total q)
    (hp : Quadratic p) (ht : Quadratic t) (x y : G) :
    FourAnalysis.polar (quadratic_twist (AddMonoidHom.fst G G) (AddMonoidHom.snd G G)
      (refinement_quadratic hq) hp ht) ((coords D).lift x) ((coords D).symm.lift y) =
      -cross D (B 0 - FourAnalysis.polar hp) (B 1 - FourAnalysis.polar ht) x y := by
  rw [lift_fst,lift_snd,polar_twist (refinement_quadratic hq) hp ht,refinement_polar hq,total_cross,cross_apply,cross_apply]
  change -(B 1 x y - B 0 x (D.M y)) +
    (FourAnalysis.polar hp x (-D.M y) + FourAnalysis.polar ht x y) = _
  simp only [map_neg, AddMonoidHom.sub_apply]
  abel

def value (m : ℕ) := Real.sqrt ((m.sqrt : ℝ)⁻¹)

theorem value_sq (n : ℕ) : value (n ^ 2) = Real.sqrt ((n : ℝ)⁻¹) := by
  rw [value,sq,Nat.sqrt_eq]

theorem value_antitone {m n : ℕ} (hm : 0 < m) (h : m ≤ n) : value n ≤ value m := by
  apply Real.sqrt_le_sqrt
  rw [← one_div, ← one_div]
  apply one_div_le_one_div_of_le
  · exact_mod_cast Nat.sqrt_pos.mpr hm
  · exact_mod_cast Nat.sqrt_le_sqrt h

variable [Fintype G]

theorem exact_upper (hb : Polarizes D A B) (hq : Refines (D.table B).total q)
    (hp : Quadratic p) (ht : Quadratic t) {r s : G → ℂ}
    (hr : Bounded r) (hs : Bounded s) :
    bias (AddMonoidHom.fst G G) (AddMonoidHom.snd G G) D.u D.v
      (phase ∘ q) p t r s ≤ value (rho D A) := by
  let P := B 0 - FourAnalysis.polar hp
  let Q := B 1 - FourAnalysis.polar ht
  have hP (x y) : alt P x y = A x y :=
    (polar_remove _ _ (polar_symm hp) x y).trans (hb.first x y)
  have hQ (x y) : alt Q x y = A (D.M x) y :=
    (polar_remove _ _ (polar_symm ht) x y).trans (hb.second x y)
  have hu := value_antitone (rho_pos hb.admissible) (rho_cross_le hP hQ)
  rw [value_sq] at hu
  refine le_trans ?_ hu
  exact (FourLower.exact_twist (coords D) _ _ (refinement_quadratic hq) hp ht
    (cross D P Q) (cross_twist hq hp ht)).2 ⟨r,s,hr,hs,rfl⟩

omit [Fintype G] in
theorem choose_twist {P Q : Pairing G} (h : ∀ x y, alt P x y = alt Q x y) :
    ∃ (p : G → ℂ) (hp : Quadratic p), P - FourAnalysis.polar hp = Q := by
  obtain ⟨u,hu⟩ := exists_refinement (Q-P) (symmetric_diff fun x y => (h x y).symm)
  refine ⟨_,refinement_quadratic hu,?_⟩
  ext x y
  rw [AddMonoidHom.sub_apply,AddMonoidHom.sub_apply,refinement_polar hu]
  simp only [AddMonoidHom.sub_apply]
  abel

theorem exact_attained (hb : Polarizes D A B) (hq : Refines (D.table B).total q) :
    ∃ p t r s : G → ℂ, Quadratic p ∧ Quadratic t ∧ Quadratic r ∧ Quadratic s ∧
      bias (AddMonoidHom.fst G G) (AddMonoidHom.snd G G) D.u D.v
        (phase ∘ q) p t r s = value (rho D A) := by
  obtain ⟨P,Q,hP,hQ,he⟩ := rho_cross_spec hb.admissible
  obtain ⟨p,hp,hep⟩ := choose_twist fun x y => (hb.first x y).trans (hP x y).symm
  obtain ⟨t,ht,het⟩ := choose_twist fun x y => (hb.second x y).trans (hQ x y).symm
  have hw := cross_twist hq hp ht
  rw [hep,het] at hw
  obtain ⟨r,s,hr,hs,hv⟩ := FourLower.attain_twist (coords D) _ _ (refinement_quadratic hq)
    hp ht (cross D P Q) hw
  rw [← he,value_sq]
  exact ⟨p,t,r,s,hp,ht,hr,hs,hv⟩

theorem exact_optimum (hb : Polarizes D A B) (hq : Refines (D.table B).total q) :
    IsGreatest {v : ℝ | ∃ p t r s : G → ℂ, Quadratic p ∧ Quadratic t ∧
      Bounded r ∧ Bounded s ∧ bias (AddMonoidHom.fst G G) (AddMonoidHom.snd G G)
        D.u D.v (phase ∘ q) p t r s = v} (value (rho D A)) := by
  constructor
  · obtain ⟨p,t,r,s,hp,ht,hr,hs,hv⟩ := exact_attained hb hq
    exact ⟨p,t,r,s,hp,ht,hr.bounded,hs.bounded,hv⟩
  · rintro v ⟨p,t,r,s,hp,ht,hr,hs,rfl⟩
    exact exact_upper hb hq hp ht hr hs

end FourClasses
end
