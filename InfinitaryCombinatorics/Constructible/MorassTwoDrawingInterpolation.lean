import InfinitaryCombinatorics.Constructible.MorassTwoInterpolatedEntrance
import InfinitaryCombinatorics.Constructible.MorassEmbeddings

/-! # Ordered interpolation in native ordinal coordinates

The input order embedding must have a graph in the model.
The output embeddings come with their internal graphs. The
factorization and equality of gap sets translate both ways.
-/

noncomputable section
namespace InfinitaryCombinatorics.Constructible
open Set Cardinal Ordinal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Jensen InfinitaryCombinatorics.Jensen.Morass
open InfinitaryCombinatorics.Jensen.Square InfinitaryCombinatorics.Jensen.MorassTwo
open InfinitaryCombinatorics.MorassTwo

universe u v
open InfinitaryCombinatorics.Jensen.Thinning

namespace Ordinals
variable {M : Structure.{v}} {E : Ordinals.{u,v} M} {σ α β κ : Ordinal.{u}}
variable {om h a i D A N U H t m g : M.Domain}
variable {p : σ.ToType ↪o α.ToType} {q : σ.ToType ↪o β.ToType}
  {r : α.ToType ↪o β.ToType}

def orderGaps (p : σ.ToType ↪o α.ToType) : Set σ.ToType :=
  {x | ∃ y < p x, ∀ z < x, p z < y}

theorem Represents.order_gaps (a : E.Represents t p) (x : σ.ToType) :
    ArrowGap_d t (E.point x) ↔ x ∈ orderGaps p := by
  constructor
  · rintro ⟨w,e,y,l,prior⟩
    obtain rfl := a.arrow.eq e (a.2 x)
    obtain ⟨b,lt,rfl⟩ := E.below l
    exact ⟨b,lt,fun z zx => E.point_lt.mp (prior _ (E.point_lt.mpr zx) _ (a.2 z))⟩
  rintro ⟨y,l,prior⟩
  refine ⟨_,a.2 x,_,E.point_lt.mpr l,?_⟩
  intro z zx b e
  obtain ⟨w,rfl,rfl⟩ := a.pair e
  exact E.point_lt.mpr (prior _ (E.point_lt.mp zx))

theorem Represents.same_gaps (a : E.Represents t p) (b : E.Represents m q) :
    SameGaps_d m t ↔ orderGaps q = orderGaps p := by
  constructor
  · intro d
    exact Set.ext fun x =>
      (b.order_gaps x).symm.trans ((d _).trans (a.order_gaps x))
  intro h z
  by_cases s : M.mem z (E.val σ)
  · obtain ⟨x,rfl⟩ := E.points s
    rw [b.order_gaps,a.order_gaps,h]
  constructor
  · rintro ⟨_,e,_⟩
    exact (s (b.1.bound_l e).1).elim
  rintro ⟨_,e,_⟩
  exact (s (a.1.bound_l e).1).elim

theorem Represents.factor_with_gaps (a : E.Represents t p) (b : E.Represents m q)
    (c : E.Represents g r) :
    SameGaps_d m t ∧ Product_d t g m ↔
      orderGaps q = orderGaps p ∧ ∀ x, r (p x) = q x :=
  and_congr (a.same_gaps b) (a.product_iff c b)

theorem interpolate_on_branch (base : Base E.zf om (E.val κ))
    (src : Tower_d (pairs E.zf) (E.val κ) D N U H h a) (root : Rooted_d U H)
    (ia : M.mem i a) (ci : Cell_d D i (E.val σ) A) (small : α < κ)
    (input : E.Represents t p) :
    ∃ F K W R k l b c m n g X B, ∃ β < κ,
      ∃ (q : σ.ToType ↪o β.ToType) (r : α.ToType ↪o β.ToType),
      CutWitness_d (pairs E.zf) (E.val κ) D U h a i X F K W R k l b c m n ∧
      Cell_d F b (E.val β) B ∧ E.Represents m q ∧ E.Represents g r ∧
      orderGaps q = orderGaps p ∧ ∀ x, r (p x) = q x := by
  obtain ⟨F,K,W,R,k,l,b,c,m,n,g,X,d,_,leg,gaps,prod,w,B,cb,arr⟩ :=
    src.interpolated_entrance base root ia ci (E.into small) input.arrow
  have last := d.2.2.1
  obtain ⟨_,ck⟩ := d.2.2.2.2.1
  have high := last.upper base.ord
  have kl := high.ord.transitive _ last.2.2.2.2.2.1.predecessor_mem _ d.2.1.predecessor_mem
  have bk := high.bound _ kl _ _ ck
  obtain ⟨β,beta,rfl⟩ := (E.members κ w).mp (last.2.2.2.1 _ bk _ _ cb)
  have cp := (d.2.2.2.1.copies src).1
  have ci' := (cp _ ((src.upper base.ord).low.down src.2.1.predecessor_mem ia) _ _).mpr ci
  obtain ⟨q,qc⟩ := represents_iff.mpr (high.low.arrow bk ci' cb leg)
  obtain ⟨r,rc⟩ := represents_iff.mpr arr
  exact ⟨F,K,W,R,k,l,b,c,m,n,g,X,B,β,beta,q,r,d,cb,qc,rc,
    (input.factor_with_gaps qc rc).mp ⟨gaps,prod⟩⟩

end Ordinals
end InfinitaryCombinatorics.Constructible
