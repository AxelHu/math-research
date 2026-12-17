import GaussianPins.Grid

/-!
# Two fixed rational rotations suffice at one explicit size

Pigeonhole produces a short lattice vector in a narrow strip. If its
projection is too small, the same vector after a fixed very small turn
does the job. No probabilistic choice of a cover is needed here.
-/
noncomputable section
open Complex Set
namespace GaussianPins

lemma lattice.sub {z w : ℂ} (hz : lattice z) (hw : lattice w) : lattice (z-w) := by
  obtain ⟨a,b,h,k⟩ := hz
  obtain ⟨c,d,l,m⟩ := hw
  exact ⟨a-c,b-d,by simp [h,l],by simp [k,m]⟩

lemma project_bound (v : Circle) (z : ℂ) : |project v z| ≤ ‖z‖ := by
  unfold project
  exact (abs_re_le_norm _).trans (by simp)

lemma pigeon (v : Circle) :
    ∃ z : ℂ, lattice z ∧ 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 1024 ∧ |project v z| < 1/100 := by
  let f (i : Index 256) := 100 * project v (grid 256 i) + 51200
  have hb (i : Index 256) : 0 ≤ f i ∧ f i < 102401 := by
    have e := abs_le.mp ((project_bound v _).trans (grid_bound 256 i))
    unfold f
    constructor <;> push_cast at e <;> linarith
  let F (i : Index 256) : Fin 102401 :=
    ⟨⌊f i⌋₊,Nat.floor_lt (hb i).1 |>.mpr (by exact_mod_cast (hb i).2)⟩
  obtain ⟨i,j,hij,h⟩ := Fintype.exists_ne_map_eq_of_card_lt F (by simp [Index])
  have h' : ⌊f i⌋₊ = ⌊f j⌋₊ := congr_arg Fin.val h
  refine ⟨grid 256 i - grid 256 j,(grid_lattice _ i).sub (grid_lattice _ j),?_,?_,?_⟩
  · simpa [Complex.dist_eq] using grid_gap 256 i j hij
  · refine (norm_sub_le _ _).trans ?_
    exact (add_le_add (grid_bound _ _) (grid_bound _ _)).trans (by norm_num)
  · have hi := Nat.lt_floor_add_one (f i)
    have hj := Nat.lt_floor_add_one (f j)
    rw [h'] at hi
    have hi' := Nat.floor_le (hb i).1
    have hj' := Nat.floor_le (hb j).1
    rw [h'] at hi'
    rw [show project v (grid 256 i - grid 256 j) =
        project v (grid 256 i) - project v (grid 256 j) by
          simp [project,mul_sub]]
    unfold f at hi hj hi' hj'
    rw [abs_lt]
    constructor <;> linarith

def twist : Circle :=
  ⟨⟨249999999999 / 250000000001,1000000 / 250000000001⟩,by
    apply mem_sphere_zero_iff_norm.mpr
    have he : ‖(⟨249999999999 / 250000000001,1000000 / 250000000001⟩ : ℂ)‖ ^ 2
        = (1:ℝ)^2 := by rw [Complex.sq_norm,Complex.normSq_apply]; norm_num
    nlinarith [norm_nonneg (⟨249999999999 / 250000000001,1000000 / 250000000001⟩ : ℂ)]⟩

def turn (i : Fin 2) : Circle := if i = 0 then 1 else twist

def Fine (v : Circle) : Prop :=
  ∃ z : ℂ, lattice z ∧ ‖z‖ ≤ 1024 ∧ 1/1000000 ≤ |project v z| ∧ |project v z| ≤ 1/50

lemma two_turns (v : Circle) : ∃ i, Fine (v * turn i) := by
  obtain ⟨z,hz,hl,hu,h⟩ := pigeon v
  by_cases e : 1/1000000 ≤ |project v z|
  · refine ⟨0,?_⟩
    simp only [turn,if_true,mul_one]
    exact ⟨z,hz,hu,e,by linarith⟩
  refine ⟨1,z,hz,hu,?_⟩
  let t := (v:ℂ) * z
  have ht : ‖t‖ = ‖z‖ := by simp [t]
  change ¬ 1/1000000 ≤ |t.re| at e
  have he := abs_lt.mp (not_le.mp e)
  have hi := abs_le.mp ((abs_im_le_norm t).trans (ht.trans_le hu))
  have h1 : 1 ≤ |t.re| + |t.im| :=
    (hl.trans ht.ge).trans (norm_le_abs_re_add_abs_im _)
  have hp : project (v * turn 1) z =
      249999999999/250000000001 * t.re - 1000000/250000000001 * t.im := by
    rw [project,Circle.coe_mul,mul_comm (v:ℂ),mul_assoc]
    simp [turn,twist,t,Complex.mul_re]
  rw [hp]
  constructor
  · rcases le_total 0 t.im with hp|hp
    · rw [abs_of_nonneg hp] at h1
      exact le_trans (by linarith) (neg_le_abs _)
    · rw [abs_of_nonpos hp] at h1
      exact le_trans (by linarith) (le_abs_self _)
  · rw [abs_le]
    constructor <;> linarith

end GaussianPins
