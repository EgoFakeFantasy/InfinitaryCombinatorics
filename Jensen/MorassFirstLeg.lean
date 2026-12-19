import MorassPad

/-! # An old comparison can use the arrow witnessing its gap bound

The comparison and the gap test can supply different arrows. They send
the specified point to the same value. Agreement before that point
allows the second arrow to carry all earlier marks too.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Morass
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square InfinitaryCombinatorics.Jensen.Fine

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

set_predicate FirstLeg_d / firstLegMorass_m (D S i j k l r x z a b f) in M :=
  ⟪Map_d(D,k,l,f) ∧ rd_entry0_sat_l(a,b,f) ∧
    (∀ t ∈ x, ∀ v u, rd_entry0_sat_l(t,v,r) → Located_d(S,i,t,k,u) →
      ∃ w, Located_d(S,j,v,l,w) ∧ rd_entry0_sat_l(u,w,f)) ∧
    ∀ t ∈ a, ∀ v, rd_entry0_sat_l(t,v,f) → ∀ w ∈ v,
      (∃ s, rd_entry0_sat_l(s,w,f)) ∨ MarkBound_d(S,j,z,l,w)⟫

theoremₛ Prepared_d.first_leg (prep : Prepared_d G D h S) (ctx : Stage Z D h)
    (gaps : ComparisonGaps_d G D h S) (ih : M.mem i h) (jh : M.mem j h)
    (ij : M.mem i j) (m : Recorded_d G i j r) (xz : Rd_entry_d x z r)
    (ka : Located_d S i x k a) (lb : Located_d S j z l b) :
    ∃ f, FirstLeg_d D S i j k l r x z a b f := by
  obtain ⟨g,mg,p,read⟩ := prep.2.2.1 _ ih _ jh ij _ _ _ _ _ _ _ m xz ka lb
  obtain ⟨f,mf,q,test⟩ := gaps _ ih _ jh ij _ _ _ _ _ _ ⟨r,m,xz⟩ ka lb
  have d := ctx.agree (prep.1.place jh lb).1 mg mf p q
  refine ⟨f,mf,q,?_,test⟩
  intro t tx v u tv tu
  obtain ⟨w,vw,uw⟩ := read _ tx _ _ tv tu
  exact ⟨w,vw,d.2 _ ((prep.1.order ih tu ka).1.mp tx) _ uw⟩

theoremₛ MarkBound_d.transport (p : MarkBound_d S j z l b)
    (ctx : Stage Z D n) (hn : M.mem h n) (law : NodeLaws_d G h) (jh : M.mem j h)
    (m : Recorded_d G j h g) (zy : Rd_entry_d z y g)
    (mf : Map_d D l h f) (read : ReadsBelow_d S F j l g z f)
    (bc : Rd_entry_d b c f) : RankBound_d F y c := by
  obtain ⟨x,xz,a,r,le⟩ := p
  obtain ⟨t,ty,xt⟩ := (law.1 _ jh _ _ _ m zy _ xz).1
  obtain ⟨d,td,ad⟩ := read _ xz _ _ xt r
  refine ⟨t,ty,d,td,?_⟩
  rcases le with rfl|l
  · exact .inl (ctx.value hn mf bc ad)
  exact .inr ((ctx.strict hn mf bc ad).mp l)

theoremₛ FirstLeg_d.gaps (leg : FirstLeg_d D S i j k l r x z a b f)
    (ctx : Stage Z D n) (hn : M.mem h n) (law : NodeLaws_d G h) (jh : M.mem j h)
    (m : Recorded_d G j h g) (zy : Rd_entry_d z y g)
    (mt : Map_d D l h t) (read : ReadsBelow_d S F j l g z t)
    (gaps : GapsBelow_d F y b t) (mp : Map_d D k h p) (comp : Product_d f t p) :
    GapsBelow_d F y a p := by
  obtain ⟨mf,ab,_,test⟩ := leg
  intro u ua v uv w wv
  obtain ⟨c,uc,cv⟩ := ctx.mid hn mf mt mp comp uv
  have cb := (ctx.strict (ctx.down hn mt.1) mf uc ab).mp ua
  rcases gaps _ cb _ cv _ wv with ⟨s,sw⟩|d
  · rcases test _ ua _ uc _ ((ctx.strict hn mt sw cv).mpr wv) with ⟨q,qs⟩|e
    · exact .inl ⟨q,comp _ _ _ qs sw⟩
    exact .inr (e.transport ctx hn law jh m zy mt read sw)
  exact .inr d

end InfinitaryCombinatorics.Jensen.Morass
