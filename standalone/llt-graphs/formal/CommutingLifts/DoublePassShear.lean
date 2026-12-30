module
public import CommutingLifts.DoublePassRank

/-!
# Simultaneous triangular coordinates for the two ordered power tests
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace DoublePass

open scoped Classical

open Module LinearMap

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {R : ℕ} (A : Board K V R)

namespace Board

/-- Inverse change of variables, followed by the quotient map. -/
def plane : Four V →ₗ[K] A.Next where
  toFun q := A.p (q.1 + A.x q.2.1 + A.y q.2.2.1 + A.x (A.y q.2.2.2))
    (q.2.1 + A.y q.2.2.2) (q.2.2.1 + A.x q.2.2.2) q.2.2.2
  map_add' u v := by
    simp only [Prod.fst_add, Prod.snd_add, map_add, A.p_add]
    congr 1 <;> abel
  map_smul' t u := by simp [A.p_smul, smul_add]

theorem plane_eq (a b c d : V) :
    A.plane (a,b,c,d) =
      A.p (a + A.x b + A.y c + A.x (A.y d)) (b + A.y d) (c + A.x d) d := rfl

theorem plane_surjective : Function.Surjective A.plane := by
  intro z
  obtain ⟨a,b,c,d,rfl⟩ := A.p_surj z
  refine ⟨(a - A.x b - A.y c + A.x (A.y d), b - A.y d, c - A.x d, d), ?_⟩
  rw [A.plane_eq, map_sub, map_sub, commuteAt A.xy]
  congr 1 <;> abel

def flipRaw : End K (Four V) where
  toFun q := (A.s q.1, A.s q.2.2.1, A.s q.2.1, A.s q.2.2.2)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

theorem plane_flip (q : Four V) : A.plane (A.flipRaw q) = A.step.s (A.plane q) := by
  obtain ⟨a,b,c,d⟩ := q
  change A.plane (A.s a,A.s c,A.s b,A.s d) = _
  rw [A.plane_eq, A.plane_eq, A.step_s]
  simp only [map_add, A.sx, A.sy, commuteAt A.xy, A.p_eq]
  refine ⟨by abel, by simp, by simp, A.negLose ?_⟩
  rw [A.mem_neg, map_sub, A.ss, neg_sub]

abbrev Table (a b : ℕ) :=
  V × (V ⧸ range (A.x^a)) × (V ⧸ range (A.y^b)) × (V ⧸ A.box a b)

def packet (a b : ℕ) : Four V →ₗ[K] A.Table a b where
  toFun q := (q.1, (range (A.x^a)).mkQ q.2.1, (range (A.y^b)).mkQ q.2.2.1,
    (A.box a b).mkQ q.2.2.2)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

theorem packet_zero (i j : ℕ) (a b c d : V) :
    A.packet i j (a,b,c,d) = 0 ↔ a = 0 ∧ b ∈ range (A.x^i) ∧ c ∈ range (A.y^j) ∧
    d ∈ A.box i j := by
  simp [packet, Prod.ext_iff, Submodule.Quotient.mk_eq_zero]

theorem packet_surjective (i j : ℕ) : Function.Surjective (A.packet i j) := by
  rintro ⟨a,b,c,d⟩
  obtain ⟨b,rfl⟩ := (range (A.x^i)).mkQ_surjective b
  obtain ⟨c,rfl⟩ := (range (A.y^j)).mkQ_surjective c
  obtain ⟨d,rfl⟩ := (A.box i j).mkQ_surjective d
  exact ⟨(a,b,c,d),rfl⟩

def loss : V →ₗ[K] Four V where
  toFun z := (A.x (A.y z), -A.y z, -A.x z, z)
  map_add' _ _ := by simp [add_comm]
  map_smul' _ _ := by simp

theorem plane_loss (z : V) : A.plane (A.loss z) = A.p 0 0 0 z := by
  change A.plane (A.x (A.y z), -A.y z, -A.x z, z) = _
  simp [A.plane_eq, commuteAt A.xy]

theorem loss_kernel {a b : ℕ} (hab : a ≤ b) :
    A.neg ⊓ ker ((A.packet a b).comp A.loss) = A.minor a b := by
  ext z
  rw [Submodule.mem_inf, A.in_minor, mem_ker, LinearMap.comp_apply]
  change z ∈ A.neg ∧ A.packet a b (A.x (A.y z), -A.y z, -A.x z, z) = 0 ↔ _
  rw [A.packet_zero, Submodule.neg_mem_iff, Submodule.neg_mem_iff, commuteAt A.xy]
  constructor
  · rintro ⟨h,t,_,u,v⟩
    exact ⟨⟨⟨h,v⟩,u⟩,t⟩
  · rintro ⟨⟨⟨h,v⟩,u⟩,t⟩
    have h' := A.flipped u
    rw [A.sx, A.mem_neg.mp h, map_neg, Submodule.neg_mem_iff] at h'
    exact ⟨h,t,imLower hab h',u,v⟩

end Board

end DoublePass

end
end CommutingLifts
