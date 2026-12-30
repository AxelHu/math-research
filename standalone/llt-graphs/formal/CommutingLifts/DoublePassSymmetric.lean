module
public import CommutingLifts.DoublePassPowers

/-!
# An explicit presentation for the symmetric tests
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

def coin (i : ℕ) := A.neg ⊔ A.box i i

abbrev HalfTable (i : ℕ) :=
  (V ⧸ A.neg) × (V ⧸ range (A.x^i)) × (V ⧸ A.coin i)

def halfPacket (i : ℕ) : Four V →ₗ[K] A.HalfTable i where
  toFun q :=
    (A.neg.mkQ q.1, (range (A.x^i)).mkQ (q.2.1 + A.s q.2.2.1), (A.coin i).mkQ q.2.2.2)
  map_add' u v := by
    simp only [Prod.fst_add, Prod.snd_add, map_add]
    congr 2
    exact add_add_add_comm _ _ _ _
  map_smul' _ _ := by simp [smul_add]

theorem half_surj (i : ℕ) : Function.Surjective (A.halfPacket i) := by
  rintro ⟨a,b,d⟩
  obtain ⟨a,rfl⟩ := A.neg.mkQ_surjective a
  obtain ⟨b,rfl⟩ := (range (A.x^i)).mkQ_surjective b
  obtain ⟨d,rfl⟩ := (A.coin i).mkQ_surjective d
  exact ⟨(a,b,0,d), by simp [halfPacket]⟩

theorem packet_flip_zero (i : ℕ) {q : Four V} (h : A.packet i i q = 0) :
    A.packet i i (A.flipRaw q) = 0 := by
  obtain ⟨a,b,c,d⟩ := q
  change A.packet i i (A.s a,A.s c,A.s b,A.s d) = 0
  rw [A.packet_zero] at h ⊢
  exact ⟨by rw [h.1, map_zero], A.flipped h.2.2.1, A.flipped' h.2.1, A.box_flip h.2.2.2⟩

theorem flip_loss {z : V} (hz : z ∈ A.neg) :
    A.flipRaw (A.loss z) = -A.loss z := by
  simp [flipRaw,loss,A.sx,A.sy,A.mem_neg.mp hz,commuteAt A.xy]

theorem flip_flip (q : Four V) : A.flipRaw (A.flipRaw q) = q := by
  simp [flipRaw,A.ss]

variable [CharZero K]

theorem sym_test (i : ℕ) (v : V) :
    v ∈ A.coin i ↔ v + A.s v ∈ A.box i i := by
  constructor
  · intro h
    obtain ⟨n,hn,w,hw,rfl⟩ := Submodule.mem_sup.mp h
    rw [map_add, A.mem_neg.mp hn, add_add_add_comm, add_neg_cancel, zero_add]
    exact (A.box _ _).add_mem hw (A.box_flip hw)
  · intro h
    have ht : v - A.s v ∈ A.neg := by rw [A.mem_neg, map_sub, A.ss, neg_sub]
    have e : (v-A.s v) + (v+A.s v) ∈ A.coin i :=
      Submodule.mem_sup.mpr ⟨_,ht,_,h,rfl⟩
    rw [show v-A.s v+(v+A.s v) = v+v by abel] at e
    rw [← twice (K := K) v]
    exact (A.coin i).smul_mem _ e

theorem symmetric_packet {i : ℕ} (hi : i ≤ R) {q : Four V} (he : A.flipRaw q = q) :
    A.plane q ∈ A.step.box (i+1) (i+1) ↔ A.packet i i q = 0 := by
  rw [A.packet_criterion hi hi]
  constructor
  · rintro ⟨z,hz,h⟩
    rw [LinearMap.comp_apply] at h
    have he' := A.packet_flip_zero i (q := q-A.loss z) (by rw [map_sub,h,sub_self])
    rw [map_sub, he, A.flip_loss hz, map_sub, map_neg, h, sub_eq_zero] at he'
    exact minusSelf (K := K) he'
  · intro h
    rw [h]
    exact zero_mem _

theorem half_zero (i : ℕ) (q : Four V) :
    A.packet i i (q + A.flipRaw q) = 0 ↔ A.halfPacket i q = 0 := by
  obtain ⟨a,b,c,d⟩ := q
  change A.packet i i (a+A.s a,b+A.s c,c+A.s b,d+A.s d) = 0 ↔ _
  rw [A.packet_zero]
  simp only [halfPacket, LinearMap.coe_mk, AddHom.coe_mk, Prod.ext_iff, Prod.fst_zero,
    Prod.snd_zero, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  rw [← A.sym_test, A.mem_neg, add_comm a, add_eq_zero_iff_eq_neg]
  constructor
  · rintro ⟨h,k,_,d⟩
    exact ⟨h,k,d⟩
  · rintro ⟨h,k,d⟩
    have e := A.flipped' k
    rw [map_add,A.ss,add_comm] at e
    exact ⟨h,k,e,d⟩

theorem half_criterion {i : ℕ} (hi : i ≤ R) (q : Four V) :
    A.plane q ∈ A.step.coin (i+1) ↔ A.halfPacket i q = 0 := by
  rw [A.step.sym_test, ← A.plane_flip, ← map_add,
      A.symmetric_packet hi (by rw [map_add,A.flip_flip,add_comm]), A.half_zero]

end Board

end DoublePass

end
end CommutingLifts
