import InfinitaryCombinatorics.MAD.RowMatching
import InfinitaryCombinatorics.MAD.KatetovMaximal

/-!
# Localizing the Sacks trace at perfect sets in the quotient

Hrušák–García Ferreira, Theorem 5.10. The equality of the generated
ideals lets us count rows of the *original* family by reducing its
restriction to the Sacks trace. The topological window belongs to
the *quotient* family. No extra hypothesis on either cardinal is needed.
-/
namespace InfinitaryCombinatorics.TBE.PsiSpace
open Set Cardinal MADTheory MADTheory.Grouping Forcing TopologicalSpace

variable {A B : Set (Set ℕ)}

/-- Every open set meeting a preperfect set in the new compactification
has continuum many infinite traces in the old family. -/
theorem heavy_window (ha : MAD A) (hb : ADFamily B) (same : ∀ s, InIdeal B s ↔ InIdeal A s)
    {K O : Set (PsiBeta B)} (hp : Preperfect K) (ho : IsOpen O) (ne : (O ∩ K).Nonempty) :
    𝔠 ≤ #(support A (nat ⁻¹' (stoneCechUnit ⁻¹' O))) := by
  let s := nat ⁻¹' (stoneCechUnit ⁻¹' O)
  obtain ⟨f,hit,red⟩ := Sacks.TraceWindow.reduction_on (J := generatedIdeal A)
    (denseRange_stoneCechUnit.comp (denseRange_nat hb.1) continuous_stoneCechUnit)
    (fun a k => countable_beta_hull hb ((same a).mpr k)) hp ho ne
  have inS (i) : f i ∈ s := hit i
  have pos : ¬ InIdeal A s := by
    intro h
    exact Sacks.trace_admissible.1 (Sacks.trace.subset_small (red s h)
      (fun i _ => inS i))
  let f' : List Bool → s := fun i => ⟨f i,inS i⟩
  have rel : SetIdeal.Katetov (generatedIdeal (traceFamily A s)) Sacks.trace := by
    refine ⟨f',fun t ht => Sacks.trace.subset_small
      (red (Subtype.val '' t) (traceFamily_ideal.mp ht)) ?_⟩
    exact fun i m => mem_image_of_mem Subtype.val (show f' i ∈ t from m)
  have hi : s.Infinite := fun h => pos (inIdeal_of_finite A h)
  obtain ⟨g,hg⟩ := Function.Embedding.schroeder_bernstein
    (Subtype.val_injective (p := fun n => n ∈ s)) (hi.natEmbedding _).injective
  let e : s ≃ ℕ := Equiv.ofBijective g hg
  have lb := Sacks.continuum_le_of_reduction (relabel_mad e (traceFamily_mad ha pos))
    ((relabel_katetov e (traceFamily A s)).2.trans rel)
  have sub : traceFamily A s ⊆ (fun a : A => (Subtype.val : s → ℕ) ⁻¹' a.val) ''
      support A s := by
    rintro b ⟨ib,a,hm,rfl⟩
    refine ⟨⟨a,hm⟩,?_,rfl⟩
    exact (ib.image Subtype.val_injective.injOn).mono fun _ h => by
      obtain ⟨x,hx,rfl⟩ := h
      exact ⟨x.property,hx⟩
  exact lb.trans (mk_image_le.trans ((mk_le_mk_of_subset sub).trans mk_image_le))

/-- Two disjoint neighbourhood closures force incompatible traces. -/
theorem no_preperfect_of_meets (ha : MAD A) (hb : ADFamily B)
    (same : ∀ s, InIdeal B s ↔ InIdeal A s) (meet : Meets A B)
    {K : Set (PsiBeta B)} (hp : Preperfect K) : K = ∅ := by
  apply not_nonempty_iff_eq_empty.mp
  rintro ⟨x,hx⟩
  obtain ⟨y,⟨_,hy⟩,n⟩ := preperfect_iff_nhds.mp hp x hx _ Filter.univ_mem
  obtain ⟨U,u,p,V,v,q,dis⟩ := exists_open_nhds_disjoint_closure n
  obtain ⟨a,m,h,k⟩ := meet _ _ (heavy_window ha hb same hp p ⟨y,u,hy⟩)
    (heavy_window ha hb same hp q ⟨x,v,hx⟩)
  exact disjoint_left.mp dis (point_in_lift_closure (a := ⟨a,m⟩) (U := U) h)
    (point_in_lift_closure (a := ⟨a,m⟩) (U := V) k)

/-- In particular the whole Stone–Čech compactification is totally disconnected. -/
theorem disconnected_of_meets (ha : MAD A) (hb : ADFamily B)
    (same : ∀ s, InIdeal B s ↔ InIdeal A s) (meet : Meets A B) :
    TotallyDisconnectedSpace (PsiBeta B) := by
  refine ⟨fun s _ con => ?_⟩
  intro x hx y hy
  by_contra ne
  have pp : Preperfect s := IsPreconnected.preperfect_of_nontrivial ⟨x,hx,y,hy,ne⟩ con
  exact (show s.Nonempty from ⟨x,hx⟩).ne_empty (no_preperfect_of_meets ha hb same meet pp)

/-- In particular there is a clopen basis in the actual remainder. -/
theorem bases_of_meets (ha : MAD A) (hb : ADFamily B) (same : ∀ s, InIdeal B s ↔ InIdeal A s)
    (meet : Meets A B) :
    IsTopologicalBasis {s : Set (PsiBeta B) | IsClopen s} ∧
      IsTopologicalBasis {s : Set (remainder B) | IsClopen s} := by
  letI := disconnected_of_meets ha hb same meet
  letI : CompactSpace (remainder B) := isCompact_iff_compactSpace.mp
    (remainder_closed hb).isCompact
  exact ⟨isTopologicalBasis_isClopen,isTopologicalBasis_isClopen⟩

end InfinitaryCombinatorics.TBE.PsiSpace
