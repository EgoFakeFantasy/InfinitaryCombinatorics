import InfinitaryCombinatorics.PCF.OuterLeafPool

/-!
# Direct and flattened readings simultaneously high on a different selection
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E H S T X Y : Set (Point δ)} {J U K : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r R : ℕ}
  {i j : Point δ} {e f : ℕ → Point δ} {x : Point δ → ℕ → Point δ}
  {q : Point δ → Point δ} {b c : ℕ → Cardinal.{u}}
  {L : ℕ → Point δ → Cardinal.{u}}
  {P : ℕ × ℕ → Point δ → Prop} {z : ℕ × ℕ → Prop}
  {D : Set (Point δ)} {d N : ℕ}

def SharedOuterLeaves (k : Point δ → Cardinal.{u})
    (G : Cardinal.{u} → Set (Point δ × ℕ)) (E : Set (Point δ))
    (i : Point δ) (a R : ℕ) : Prop :=
  ∃ T X Y e x q L b c z,
    SharedCutWitness k G E T X Y i a R e x q L b c z ∧
      T ⊆ E ∧
      (∀ U, CutLaw T i U → ∃ τ, FullRowsOn k U i a τ) ∧
      FullRowsOn k ((Ideal.finiteSet ℕ).pushforward e) i a (b 0) ∧
      FullRowsOn k (((Ideal.finiteSet ℕ).pushforward e).fubini (innerCutLaw x)) i a (c 0)

theorem StrictBlockLadder.outer_leaves (w : StrictBlockLadder k (E ∩ D) i a f c)
    (h : CutRowData k μ G C) (hp : TracePlateau k μ G E d)
    (hd : δ.IsRegular) (hc : ∀ j ∈ E, Order.cof (Iio j) = ℵ₀)
    (hi : Order.cof (Iio i) = ℵ₀) (hD : IsClub D)
    (ha : ∀ j ∈ D, ∀ l ∈ E ∩ D, l < j → ∃ K, CutLaw E j K ∧ RowAnchor μ G l K) :
    ∃ N R, SharedOuterLeaves k G E i N R := by
  obtain ⟨X,hX,hc',ht,N,hN,hv⟩ := w.outer_pool h hp hd hc hi hD ha
  let T := range (fun s => f (s+1))
  have hT : T ⊆ E := by
    rintro _ ⟨s,rfl⟩
    exact (w.sites (s+1)).1.1
  obtain ⟨e,x,q,L,b,c',z,p⟩ := double_row_choices h w.without_first hi ht
    (fun _ hj => hc _ (hT hj)) (firstHatTest k G i)
  obtain ⟨Y,v⟩ := p.trim
  obtain ⟨R,hR⟩ := v.omit h hv
  have h' : SharedCutWitness k G E T X Y i N R e x q L b c' z :=
    ⟨p,hX,hc',hv,v,hR,fun _ hl => hp.singular _ (hX (v.pool hl))⟩
  have htop (U) (hu : CutLaw T i U) : ∃ τ, FullRowsOn k U i N τ := by
    obtain ⟨τ,hτ,hl,hs⟩ := w.all_range hu
    exact ⟨τ,hτ,hl,fun n hn => hs n (hN.trans hn)⟩
  refine ⟨N,R,T,X,Y,e,x,q,L,b,c',z,h',hT,htop,?_,
    h'.high h.aleph (p.products h.aleph).proper (fun _ h₀ => h₀)⟩
  apply all_tail_to_frechet (c := b) htop h.aleph
    (Ideal.finiteSet_isProper.pushforward _) _ p.direct
  exact fun _ hU hl => ⟨hU,hl _ ((Ideal.finiteSet ℕ).eventually_of_forall p.outer),
    fun l hlt => hl _ (p.cofinal l hlt)⟩

end InfinitaryCombinatorics.PCF
