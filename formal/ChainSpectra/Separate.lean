import ChainSpectra.Ceiling
import ChainSpectra.Fibres

/-! A simultaneous lower bound at each pair of ordinal stages. -/

open Set Topology Order
namespace ChainSpectra

universe u

variable {X Y Z : Type*} {K : Set X} {L : Set Y} {f : X × Y → Z}

def Separate (f : X × Y → Z) (K : Set X) (L : Set Y) : Prop :=
  (∀ y ∈ L, FiniteFibres (fun x => f (x,y)) K) ∧
    (∀ x ∈ K, FiniteFibres (fun y => f (x,y)) L)

theorem Separate.mono (h : Separate f K L) {A : Set X} {B : Set Y}
    (ha : A ⊆ K) (hb : B ⊆ L) : Separate f A B :=
  ⟨fun y hy => (h.1 y (hb hy)).mono ha, fun x hx => (h.2 x (ha hx)).mono hb⟩

variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [T2Space X] [T2Space Y] [T2Space Z]

theorem separate_lower (hc : IsCompact K) (hd : IsCompact L)
    (hf : ContinuousOn f (K ×ˢ L)) (h : Separate f K L) (a b : Ordinal.{u}) :
    ∀ x ∈ tower K a, ∀ y ∈ tower L b,
      f (x,y) ∈ tower (f '' (K ×ˢ L)) (nsum a b) := by
  have hclosed := ((hc.prod hd).image_of_continuousOn hf).isClosed
  revert b
  induction a using Ordinal.lt_wf.induction with
  | h a ia =>
    intro b
    induction b using Ordinal.lt_wf.induction with
    | h b ib =>
      intro x hx y hy
      have hx' := tower_subset _ _ hx
      have hy' := tower_subset _ _ hy
      refine at_all_earlier ⟨(x,y),⟨hx',hy'⟩,rfl⟩ ?_
      intro c hc'
      rw [tower_succ hclosed]
      rcases lt_nsum.mp hc' with ⟨i,hi,hci⟩|⟨j,hj,hcj⟩
      · have hf' : ContinuousOn (fun t => f (t,y)) K :=
          hf.comp (continuous_id.prodMk continuous_const).continuousOn
            (fun _ ht => ⟨ht,hy'⟩)
        have hxD := tower_anti K (succ_le_of_lt hi) hx
        rw [tower_succ hc.isClosed] at hxD
        refine derivedSet_mono _ _ ?_
          (finite_fibre_push hf' (h.1 y hy') hx' (tower_subset _ _) hxD)
        rintro _ ⟨t,ht,rfl⟩
        exact tower_anti _ hci (ia i hi b t ht y hy)
      · have hf' : ContinuousOn (fun t => f (x,t)) L :=
          hf.comp (continuous_const.prodMk continuous_id).continuousOn
            (fun _ ht => ⟨hx',ht⟩)
        have hyD := tower_anti L (succ_le_of_lt hj) hy
        rw [tower_succ hd.isClosed] at hyD
        refine derivedSet_mono _ _ ?_
          (finite_fibre_push hf' (h.2 x hx') hy' (tower_subset _ _) hyD)
        rintro _ ⟨t,ht,rfl⟩
        exact tower_anti _ hcj (ib j hj x hx t ht)

end ChainSpectra
