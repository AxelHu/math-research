import MultiplicativeConvolutions.BareAffineSystem
import MultiplicativeConvolutions.Weighted

/-! The two maxima in Section 7 and the paper's strict weighted inequality, represented on the actual Euclidean subspace and original Fréchet derivative. Their positive gap is uniform: both integer ranks and all possible finite subset sums lie in a fixed finite set. -/
noncomputable section
namespace MultiplicativeConvolutions.WeightedCriterion
open Set Module
open MultiplicativeConvolutions.AnalyticActualDifferential MultiplicativeConvolutions.EuclideanKernelProjection
open scoped Classical
variable {I : Type*} [Fintype I] {q : ℕ}
abbrev E (I : Type*) [Fintype I]:=EuclideanSpace ℝ I
def coordinate (i : I) : E I:=coords.symm (Pi.single i 1)
def good (V : Submodule ℝ (E I)) (S : Finset I) : Prop:=
  LinearIndependent ℝ (fun i : S=>Vᗮ.orthogonalProjection (coordinate i.val))
def weight (w : I→ℝ) (S : Finset I):=∑ i∈S,w i
def families (V : Submodule ℝ (E I)):=Finset.univ.filter (good V)
theorem families_nonempty (V : Submodule ℝ (E I)) : (families V).Nonempty:=
  ⟨∅,Finset.mem_filter.mpr ⟨Finset.mem_univ _,linearIndependent_empty_type⟩⟩
def picked (w : I→ℝ) (V : Submodule ℝ (E I)) : Finset I:=
  (Finset.exists_max_image (families V) (weight w) (families_nonempty V)).choose
def L (w : I→ℝ) (V : Submodule ℝ (E I)):=weight w (picked w V)
theorem picked_good (w : I→ℝ) (V : Submodule ℝ (E I)) : good V (picked w V):=
  (Finset.mem_filter.mp (Finset.exists_max_image (families V) (weight w) (families_nonempty V)).choose_spec.1).2
theorem weight_le (w : I→ℝ) (V : Submodule ℝ (E I)) (S : Finset I) (h : good V S) : weight w S≤L w V:=
  (Finset.exists_max_image (families V) (weight w) (families_nonempty V)).choose_spec.2 S (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
theorem L_le_codim (w : I→ℝ) (hw : ∀ i,w i≤1) (V : Submodule ℝ (E I)) : L w V≤finrank ℝ Vᗮ:=by
  let S:=picked w V
  have hi:=(picked_good w V).fintype_card_le_finrank
  have hc : S.card≤finrank ℝ Vᗮ:=by simpa only [Fintype.card_coe] using hi
  have hb : weight w S≤(S.card:ℝ):=by simpa [weight] using (Finset.sum_le_sum (s:=S) (g:=fun _=> (1:ℝ)) fun i _=>hw i)
  exact hb.trans (by exact_mod_cast hc)
def rankAt (F : (I→ℝ)→Fin q→ℝ) (x : I→ℝ) (V : Submodule ℝ (E I)):=
  finrank ℝ (LinearMap.range ((actual F x).toLinearMap.domRestrict V))
theorem rankAt_le (F : (I→ℝ)→Fin q→ℝ) (x : I→ℝ) (V : Submodule ℝ (E I)) : rankAt F x V≤q:=by
  simpa only [finrank_euclideanSpace,Fintype.card_fin] using (LinearMap.range ((actual F x).toLinearMap.domRestrict V)).finrank_le
def ranks (Ω : Set (I→ℝ)) (F : (I→ℝ)→Fin q→ℝ) (V : Submodule ℝ (E I)):=
  (Finset.range (q+1)).filter (fun r=>∃ x∈Ω,rankAt F x V=r)
theorem rank_mem {Ω : Set (I→ℝ)} (F : (I→ℝ)→Fin q→ℝ) (V : Submodule ℝ (E I)) {x} (hx : x∈Ω) :
    rankAt F x V∈ranks Ω F V:=Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (rankAt_le ..)),x,hx,rfl⟩
def maxRank {Ω : Set (I→ℝ)} (hΩ : Ω.Nonempty) (F : (I→ℝ)→Fin q→ℝ) (V : Submodule ℝ (E I)):=
  (ranks Ω F V).max' ⟨_,rank_mem F V hΩ.choose_spec⟩
theorem rank_attains {Ω : Set (I→ℝ)} (hΩ : Ω.Nonempty) (F : (I→ℝ)→Fin q→ℝ) (V : Submodule ℝ (E I)) :
    ∃ x∈Ω,rankAt F x V=maxRank hΩ F V:=(Finset.mem_filter.mp ((ranks Ω F V).max'_mem _)).2
theorem rank_le_max {Ω : Set (I→ℝ)} (hΩ : Ω.Nonempty) (F : (I→ℝ)→Fin q→ℝ) (V : Submodule ℝ (E I)) {x} (hx : x∈Ω) :
    rankAt F x V≤maxRank hΩ F V:=(ranks Ω F V).le_max' _ (rank_mem F V hx)
def Condition {Ω : Set (I→ℝ)} (hΩ : Ω.Nonempty) (F : (I→ℝ)→Fin q→ℝ) (w : I→ℝ) : Prop:=
  ∀ V : Submodule ℝ (E I),maxRank hΩ F V<q → (q:ℝ)<maxRank hΩ F V+L w V

theorem uniform_gap {Ω : Set (I→ℝ)} (hΩ : Ω.Nonempty) (F : (I→ℝ)→Fin q→ℝ) (w : I→ℝ) (h : Condition hΩ F w) :
    ∃ γ : ℝ,0<γ ∧ ∀ V : Submodule ℝ (E I),maxRank hΩ F V<q → (q:ℝ)+γ≤maxRank hΩ F V+L w V:=by
  let vals:=((Finset.range (q+1)).product (Finset.univ : Finset (Finset I))).image
    (fun z=>(z.1:ℝ)+weight w z.2-(q:ℝ))
  let pos:=insert (1:ℝ) (vals.filter (fun a=>0<a))
  have hp : pos.Nonempty:=⟨1,Finset.mem_insert_self ..⟩
  let γ:=pos.min' hp
  have hγ : 0<γ:=by
    rcases Finset.mem_insert.mp (pos.min'_mem hp) with he|he
    · rw [show γ=1 from he];norm_num
    · exact (Finset.mem_filter.mp he).2
  refine ⟨γ,hγ,?_⟩
  intro V hV
  have hz : (maxRank hΩ F V:ℝ)+L w V-(q:ℝ)∈vals:=Finset.mem_image.mpr
    ⟨⟨maxRank hΩ F V,picked w V⟩,Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),Finset.mem_univ _⟩,rfl⟩
  have hh:=pos.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hz,sub_pos.mpr (h V hV)⟩))
  linarith only [show γ≤(maxRank hΩ F V:ℝ)+L w V-(q:ℝ) from hh]
theorem full_on_codim_one {Ω : Set (I→ℝ)} (hΩ : Ω.Nonempty) (F : (I→ℝ)→Fin q→ℝ) (w : I→ℝ)
    (hw : ∀ i,w i≤1) (h : Condition hΩ F w) (V : Submodule ℝ (E I)) (hcod : finrank ℝ Vᗮ≤1) :
    ∃ x∈Ω,rankAt F x V=q:=by
  obtain ⟨x,hx,hr⟩:=rank_attains hΩ F V
  refine ⟨x,hx,?_⟩
  by_contra hn
  have hlt : maxRank hΩ F V<q:=lt_of_le_of_ne (hr ▸ rankAt_le F x V) (hr ▸ hn)
  have hnat : maxRank hΩ F V+1≤q:=by omega
  have hreal : (maxRank hΩ F V:ℝ)+1≤q:=by exact_mod_cast hnat
  have hL:=L_le_codim w hw V
  have hc : (finrank ℝ Vᗮ:ℝ)≤1:=by exact_mod_cast hcod
  linarith only [hreal,hL,hc,h V hlt]
end MultiplicativeConvolutions.WeightedCriterion
