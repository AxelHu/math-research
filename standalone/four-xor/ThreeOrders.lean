module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Two dimension bounds for symplectic adjoint constraints in characteristic two

The intertwiner bound only tests eigenspaces defined over the ground field.
The alternating equation is handled by a self-extension of its solution space.
-/

@[expose] public section

namespace ThreeOrders

noncomputable section
open Module Matrix

variable {K V U : Type} [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V]
    [AddCommGroup U] [Module K U] [Module.Finite K U]

/-- A space of maps with a common kernel containing D. -/
theorem constrained (A : Module.End K U) (B : Module.End K V)
    (small : ∀ c : K, 2 * finrank K (LinearMap.ker (A - c • LinearMap.id)) ≤ finrank K U)
    (D : Submodule K V) {M : Type} [AddCommGroup M] [Module K M] [Module.Finite K M]
    (f : M →ₗ[K] (V →ₗ[K] U)) (inj : Function.Injective f)
    (inter : ∀ i x, A (f i x) = f i (B x)) (zero : ∀ i, D ≤ LinearMap.ker (f i)) :
    2 * finrank K M + finrank K D * finrank K U ≤ finrank K V * finrank K U := by
  suffices ∀ r : ℕ, ∀ (E : Submodule K V), finrank K V - finrank K E = r →
      ∀ {L : Type} [AddCommGroup L] [Module K L] [Module.Finite K L]
        (g : L →ₗ[K] (V →ₗ[K] U)), Function.Injective g →
        (∀ i x, A (g i x) = g i (B x)) → (∀ i, E ≤ LinearMap.ker (g i)) →
        2 * finrank K L + finrank K E * finrank K U ≤ finrank K V * finrank K U from
    this _ D rfl f inj inter zero
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro E hr L _ _ _ g hg hi hz
    by_cases h : E = ⊤
    · have h0 : ∀ a, g a = 0 := by
        intro a
        apply LinearMap.ext
        intro x
        exact hz a (show x ∈ E from h.symm ▸ Submodule.mem_top)
      let : Subsingleton L := ⟨fun a b => hg ((h0 a).trans (h0 b).symm)⟩
      rw [Module.finrank_zero_of_subsingleton, mul_zero, zero_add]
      exact Nat.mul_le_mul_right _ E.finrank_le
    obtain ⟨x,hx⟩ : ∃ x, x ∉ E := by
      by_contra! hh
      exact h (eq_top_iff.mpr (fun y _ => hh y))
    -- The remaining maps vanish on E. Record their values at one new vector.
    let q : L →ₗ[K] U :=
      { toFun := fun a => g a x
        map_add' := by intros; rw [map_add]; rfl
        map_smul' := by intros; rw [map_smul]; rfl }
    let F := E ⊔ K ∙ x
    let R := F ⊔ K ∙ (B x)
    have hlt (T : Submodule K V) (y : V) (hy : y ∉ T) :
        finrank K T < finrank K (T ⊔ K ∙ y : Submodule K V) := by
      apply Submodule.finrank_lt_finrank_of_lt
      refine lt_of_le_of_ne le_sup_left ?_
      intro eq
      have sub : K ∙ y ≤ T := eq.symm ▸ (le_sup_right : K ∙ y ≤ T ⊔ K ∙ y)
      exact hy ((Submodule.span_singleton_le_iff_mem _ _).mp sub)
    have hf : finrank K E < finrank K F := hlt _ _ hx
    -- One new dimension permits only an eigenspace of values. Two permit all of U.
    have step : 2 * finrank K (LinearMap.range q) + finrank K E * finrank K U ≤
        finrank K R * finrank K U := by
      by_cases hy : B x ∈ F
      · obtain ⟨y,hy,u,hu,eq⟩ := Submodule.mem_sup.mp hy
        obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hu
        have sub : LinearMap.range q ≤ LinearMap.ker (A - c • LinearMap.id) := by
          rintro _ ⟨a,rfl⟩
          change A (g a x) - c • g a x = 0
          rw [hi,← eq,map_add,map_smul,LinearMap.mem_ker.mp (hz a hy),zero_add,sub_self]
        have size := Nat.mul_le_mul_left 2 (Submodule.finrank_mono sub)
        have le := Submodule.finrank_mono (show F ≤ R from le_sup_left)
        have inc := Nat.mul_le_mul_right (finrank K U) (show finrank K E + 1 ≤ finrank K R by omega)
        linarith only [inc, size, small c]
      · have h2 : finrank K F < finrank K R := hlt _ _ hy
        have inc := Nat.mul_le_mul_right (finrank K U) (show finrank K E + 2 ≤ finrank K R by omega)
        linarith only [inc, (LinearMap.range q).finrank_le]
    have le := Submodule.finrank_mono (show F ≤ R from le_sup_left)
    have lt : finrank K V - finrank K R < r := by
      have := R.finrank_le
      omega
    -- The kernel of evaluation automatically vanishes at both x and B x.
    have kill (a : LinearMap.ker q) : R ≤ LinearMap.ker (g a.val) := by
      have hx' : g a.val x = 0 := a.property
      refine sup_le (sup_le (hz a.val) ((Submodule.span_singleton_le_iff_mem _ _).mpr hx'))
        ((Submodule.span_singleton_le_iff_mem _ _).mpr ?_)
      rw [LinearMap.mem_ker,← hi,hx',map_zero]
    have tail := ih _ lt R rfl (g.comp (LinearMap.ker q).subtype)
      (hg.comp (Submodule.subtype_injective _)) (fun i => hi i.val) kill
    linarith only [step,tail,q.finrank_range_add_finrank_ker]

variable {n : ℕ}

abbrev Mat (K : Type) (n : ℕ) := Matrix (Fin n) (Fin n) K

/-- In every dimension the two complementary kernels have equal dimensions. -/
theorem small_kernel (A H : Mat K n) (unit : IsUnit H)
    (adj : Aᵀ * H + H * A = H) :
    2 * finrank K (LinearMap.ker (Matrix.toLin' A)) ≤ n := by
  have det : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).mp unit
  have he : H * (1 - A) = Aᵀ * H := by
    rw [mul_sub,mul_one,sub_eq_iff_eq_add,adj]
  have ranks := congrArg Matrix.rank he
  rw [Matrix.rank_mul_eq_right_of_isUnit_det _ _ det,
    Matrix.rank_mul_eq_left_of_isUnit_det _ _ det,Matrix.rank_transpose] at ranks
  let T := Matrix.toLin' A
  let D := LinearMap.ker T
  let E := LinearMap.ker (Matrix.toLin' (1 - A))
  have disjoint : D ⊓ E = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    obtain ⟨hd,he⟩ := Submodule.mem_inf.mp hx
    change Matrix.toLin' A x = 0 at hd
    change Matrix.toLin' (1 - A) x = 0 at he
    rw [map_sub,show Matrix.toLin' (1 : Mat K n) = LinearMap.id from Matrix.mulVecLin_one,LinearMap.sub_apply,LinearMap.id_apply,hd,sub_zero] at he
    exact he
  have sum_dim := D.finrank_sup_add_finrank_inf_eq E
  rw [disjoint,finrank_bot,add_zero] at sum_dim
  have ambient : finrank K (Fin n → K) = n := by simp
  have upper := (D ⊔ E).finrank_le
  rw [ambient,sum_dim] at upper
  have bound (B : Mat K n) : B.rank + finrank K (LinearMap.ker (Matrix.toLin' B)) = n := by
    rw [← B.finrank_range_mulVecLin]
    exact (Matrix.toLin' B).finrank_range_add_finrank_ker.trans ambient
  have h₁ : A.rank + finrank K D = n := bound A
  have h₂ : (1 - A).rank + finrank K E = n := bound (1 - A)
  change 2 * finrank K D ≤ n
  linarith only [h₁,h₂,upper,ranks]

def central (A : Mat K n) : Submodule K (Mat K n) where
  carrier := {X | A * X = X * A}
  zero_mem' := by simp
  add_mem' := by
    intro X Y hx hy
    change A * X = _ at hx
    change A * Y = _ at hy
    change A * (X + Y) = _
    rw [mul_add,add_mul,hx,hy]
  smul_mem' := by
    intro c X hx
    change A * X = _ at hx
    change A * (c • X) = _
    rw [Matrix.mul_smul,Matrix.smul_mul,hx]

variable [CharP K 2]

theorem small_eigenspace (A H : Mat K n) (unit : IsUnit H)
    (adj : Aᵀ * H + H * A = H) (c : K) :
    2 * finrank K (LinearMap.ker (Matrix.toLin' A - c • LinearMap.id)) ≤
      finrank K (Fin n → K) := by
  have relation : (A - c • (1 : Mat K n))ᵀ * H + H * (A - c • 1) = H := by
    rw [transpose_sub,transpose_smul,transpose_one,sub_mul,mul_sub,Matrix.smul_mul,one_mul,
      Matrix.mul_smul,mul_one,sub_add_sub_comm,adj]
    have z : c • H + c • H = 0 := by rw [← add_smul,CharTwo.add_self_eq_zero,zero_smul]
    rw [z,sub_zero]
  have h := small_kernel _ H unit relation
  rw [map_sub,map_smul,show Matrix.toLin' (1 : Mat K n) = LinearMap.id from Matrix.mulVecLin_one] at h
  simpa using h

/-- No field extension, triangularization, or similarity normal form is needed. -/
theorem central_bound (A H : Mat K n) (unit : IsUnit H) (adj : Aᵀ * H + H * A = H) :
    2 * finrank K (central A) ≤ n * n := by
  let C := central A
  let f := (Matrix.toLin' : Mat K n ≃ₗ[K] Module.End K (Fin n → K)).toLinearMap.comp C.subtype
  have hi (X : C) (x : Fin n → K) :
      Matrix.toLin' A (f X x) = f X (Matrix.toLin' A x) := by
    have eq : A * X.val = X.val * A := X.property
    have h := congrArg (fun B : Mat K n => B.mulVecLin x) eq
    rw [Matrix.mulVecLin_mul,Matrix.mulVecLin_mul] at h
    exact h
  have h := constrained (Matrix.toLin' A) (Matrix.toLin' A) (small_eigenspace A H unit adj)
    ⊥ f (Matrix.toLin'.injective.comp C.subtype_injective) hi (fun _ => bot_le)
  simpa [C] using h

def solutions (A : Mat K n) : Submodule K (Mat K n) where
  carrier := {T | Aᵀ * T + T * A = T}
  zero_mem' := by simp
  add_mem' := by
    intro X Y hx hy
    change Aᵀ * X + X * A = X at hx
    change Aᵀ * Y + Y * A = Y at hy
    change Aᵀ * (X + Y) + (X + Y) * A = _
    rw [mul_add,add_mul,add_add_add_comm,hx,hy]
  smul_mem' := by
    intro c X hx
    change Aᵀ * X + X * A = X at hx
    change Aᵀ * (c • X) + (c • X) * A = _
    rw [Matrix.mul_smul,Matrix.smul_mul,← smul_add,hx]

omit [CharP K 2] in
theorem solution_equiv (A H : Mat K n) (unit : IsUnit H) (adj : Aᵀ * H + H * A = H)
    (X : Mat K n) : H * X ∈ solutions A ↔ X ∈ central A := by
  change Aᵀ * (H * X) + H * X * A = H * X ↔ A * X = X * A
  have eq := congrArg (fun Y => Y * X) adj
  change (Aᵀ * H + H * A) * X = _ at eq
  rw [add_mul,mul_assoc,mul_assoc] at eq
  rw [mul_assoc H X A]
  conv_lhs => rhs; rw [← eq]
  rw [add_right_inj]
  exact ⟨fun h => unit.mul_left_cancel h.symm,fun e => by rw [e]⟩

omit [CharP K 2] in
theorem solution_dim (A H : Mat K n) (unit : IsUnit H) (adj : Aᵀ * H + H * A = H) :
    finrank K (solutions A) = finrank K (central A) := by
  let f : central A →ₗ[K] solutions A :=
    { toFun := fun X => ⟨H * X.val,(solution_equiv A H unit adj X.val).mpr X.property⟩
      map_add' := fun x y => Subtype.ext (mul_add H x.val y.val)
      map_smul' := fun c x => Subtype.ext (Matrix.mul_smul H c x.val) }
  have bij : Function.Bijective f := by
    constructor
    · exact fun x y h => Subtype.ext (unit.mul_left_cancel (congrArg Subtype.val h))
    · intro y
      obtain ⟨z,hz⟩ := unit
      have he : H * (↑(z⁻¹) * y.val) = y.val := by rw [← hz,← mul_assoc,Units.mul_inv,one_mul]
      exact ⟨⟨_,(solution_equiv A H ⟨z,hz⟩ adj _).mp (he.symm ▸ y.property)⟩,Subtype.ext he⟩
  exact (LinearEquiv.ofBijective f bij).finrank_eq.symm

omit [CharP K 2] in
theorem closed_transpose (A : Mat K n) (T : solutions A) : T.valᵀ ∈ solutions A := by
  have eq : Aᵀ * T.val + T.val * A = T.val := T.property
  have h := congrArg Matrix.transpose eq
  rw [transpose_add,transpose_mul,transpose_mul,transpose_transpose,add_comm] at h
  exact h

def symmetrize (A : Mat K n) : Module.End K (solutions A) where
  toFun X := ⟨X.val + X.valᵀ,(solutions A).add_mem X.property (closed_transpose A X)⟩
  map_add' := by
    intro X Y
    apply Subtype.ext
    change X.val + Y.val + (X.val+Y.val)ᵀ = X.val + X.valᵀ + (Y.val + Y.valᵀ)
    rw [transpose_add,add_add_add_comm]
  map_smul' := by
    intro c X
    apply Subtype.ext
    change c • X.val + (c • X.val)ᵀ = c • (X.val + X.valᵀ)
    rw [transpose_smul,smul_add]

/-- The symmetric part consists precisely of alternating solutions. -/
def alternating (A : Mat K n) : Submodule K (solutions A) where
  carrier := {T | T.valᵀ = T.val ∧ ∀ i, T.val i i = 0}
  zero_mem' := ⟨transpose_zero,fun _ => rfl⟩
  add_mem' := by
    rintro X Y ⟨hx,dx⟩ ⟨hy,dy⟩
    exact ⟨by change (X.val + Y.val)ᵀ = _; rw [transpose_add,hx,hy]; rfl,
      fun i => by change X.val i i + Y.val i i = _; rw [dx,dy,add_zero]⟩
  smul_mem' := by
    rintro c X ⟨hx,dx⟩
    exact ⟨by change (c • X.val)ᵀ = _; rw [transpose_smul,hx]; rfl,
      fun i => by change c • X.val i i = _; rw [dx,smul_zero]⟩

theorem exact_symmetrization (A : Mat K n) :
    LinearMap.range (symmetrize A) = alternating A ∧
      LinearMap.ker (symmetrize A) = alternating A := by
  have h₁ : LinearMap.range (symmetrize A) ≤ alternating A := by
    rintro _ ⟨T,rfl⟩
    constructor
    · change (T.val + T.valᵀ)ᵀ = T.val + T.valᵀ
      rw [transpose_add,transpose_transpose,add_comm]
    · intro i
      exact CharTwo.add_self_eq_zero (T.val i i)
  have h₂ : alternating A ≤ LinearMap.ker (symmetrize A) := by
    rintro T ⟨ht,_⟩
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    change T.val + T.valᵀ = 0
    rw [ht]
    ext i j
    exact CharTwo.add_self_eq_zero (T.val i j)
  have h₃ : LinearMap.ker (symmetrize A) ≤ LinearMap.range (symmetrize A) := by
    intro T h
    have he : T.val + T.valᵀ = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp h)
    have sym : T.valᵀ = T.val := by
      ext i j
      apply sub_eq_zero.mp
      rw [CharTwo.sub_eq_add,add_comm]
      exact congrArg (fun X : Mat K n => X i j) he
    have rel : Aᵀ * T.val + T.val * A = T.val := T.property
    -- Right multiplication by A supplies a preimage for each symmetric solution.
    have ha : T.val * A ∈ solutions A := by
      change Aᵀ * (T.val * A) + T.val * A * A = _
      rw [← mul_assoc,← add_mul,rel]
    refine ⟨⟨_,ha⟩,Subtype.ext ?_⟩
    change T.val * A + (T.val * A)ᵀ = T.val
    rw [transpose_mul,sym,add_comm,rel]
  exact ⟨le_antisymm h₁ (h₂.trans h₃),le_antisymm (h₃.trans h₁) h₂⟩

theorem dimensions (A H : Mat K n) (unit : IsUnit H) (adj : Aᵀ * H + H * A = H) :
    2 * finrank K (alternating A) = finrank K (central A) ∧
      2 * finrank K (central A) ≤ n * n := by
  refine ⟨?_,central_bound A H unit adj⟩
  have hd := (symmetrize A).finrank_range_add_finrank_ker
  obtain ⟨hr,hk⟩ := exact_symmetrization A
  rwa [hr,hk,← two_mul,solution_dim A H unit adj] at hd

end
end ThreeOrders
