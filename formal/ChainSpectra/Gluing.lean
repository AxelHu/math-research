import ChainSpectra.Chains
import ChainSpectra.Last
import ChainSpectra.Splice

/-! At a common vertex, two chains of highest rank can exchange
their tails and keep their ranks. -/

open Set Order
namespace ChainSpectra

universe u

variable {I : Type*} [PartialOrder I] {s t : Set I} {p : I}

abbrev chains (I : Type*) [PartialOrder I] := compatible (fun x y : I => x ≤ y)

theorem splice_chain (hs : s ∈ chains I) (ht : t ∈ chains I) (hp : p ∈ t) :
    splice (Iic p) s t ∈ chains I := by
  intro i hi j hj hne
  rcases hi with ⟨hi,his⟩ | ⟨hi,hit⟩ <;> rcases hj with ⟨hj,hjs⟩ | ⟨hj,hjt⟩
  · exact hs his hjs hne
  · exact .inl (le_trans hi ((IsChain.total ht hjt hp).resolve_left hj))
  · exact .inr (le_trans hj ((IsChain.total ht hit hp).resolve_left hi))
  · exact ht hit hjt hne

theorem last_splice {a : Ordinal.{u}} (he : tower (chains I) (succ a) = ∅)
    (hs : s ∈ tower (chains I) a) (ht : t ∈ tower (chains I) a)
    (hps : p ∈ s) (hpt : p ∈ t) :
    splice (Iic p) s t ∈ tower (chains I) a := by
  let K := chains I
  let U := {r : Set I | p ∈ r}
  have ho : IsOpen U := open_cylinder _
  have hc : IsCompact K := (closed_compatible _).isCompact
  have hm : MapsTo (exchange (Iic p)) ((K ×ˢ K) ∩ (U ×ˢ U)) (K ×ˢ K) := by
    rintro ⟨x,y⟩ ⟨⟨hx,hy⟩,hpx,hpy⟩
    exact ⟨splice_chain hx hy hpy,splice_chain hy hx hpx⟩
  have h := transport (ho.prod ho) (continuous_exchange _)
    (exchange_involutive _).injective hm (nsum a a)
  rw [last_product hc hc he he] at h
  exact (h (x := (s,t)) ⟨⟨hs,ht⟩,hps,hpt⟩).1

end ChainSpectra
