import MorassReducedCut

/-! # No new point enters an earlier slice

To test a point, capture it together with the earlier carrier
and its parameter. The full seed now generates that whole carrier,
so the reduced cut fixes the test point. A later visitor contains
its image, and restricting the visitor gives the desired slice.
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

namespace ContinuousRun
variable (run : ContinuousRun Z ω T A κ β U L B W E s p i X a Y)
include run

theoremₛ exact_slice (row : VisitedLayer Z ω A κ β X a Y α G C d r u v Q) :
    Slice_d Y G Q := by
  have arc := run.arc
  have hw := arc.hw
  obtain ⟨_,_,_,_,_,_,m,l,std,h⟩ := row.visit.2
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := row.loc.unique arc.hierarchy l
  have gy := run.toEnlargement.sub _ row.vx
  have gu := run.hull.1 _ gy
  have my := sub_comp h.1.2.1.2.1 row.sub
  intro z
  refine ⟨fun m => ⟨row.sub _ m,h.1.1 _ m⟩,?_⟩
  rintro ⟨zy,zg⟩
  obtainₛ q, add := ⟪m ∪ {G}⟫
  obtainₛ n, put := ⟪q ∪ {z}⟫
  have fq := ZF.finite_insert_l (pairs Z) Z hw std.1.1 add
  have qy : M.MemberSubset q Y := fun _ b =>
    ((add _).mp b).elim (my _) (fun e => e.symm ▸ gy)
  have ny : M.MemberSubset n Y := fun _ b =>
    ((put _).mp b).elim (qy _) (fun e => e.symm ▸ zy)
  obtain ⟨e,es⟩ := run.op.ne
  obtain ⟨_,_,_,η,_,_,_,_,_,_,_,_,_,_,nj,_,lens⟩ :=
    run.reduce es (ZF.finite_insert_l (pairs Z) Z hw fq put) ny
  have ctx := lens.map
  have nh := sub_comp nj (lens.image.left ctx.iso)
  have gh := nh _ ((put _).mpr (.inl ((add _).mpr (.inr rfl))))
  obtain ⟨cd,cf⟩ := arc.hierarchy.down row.loc.1 run.loc.1 gu ctx.cut.right ctx.cb gh
  have mh := fun x (xm : M.mem x m) => nh _ ((put _).mpr (.inl ((add _).mpr (.inl xm))))
  have sub := std.1.2.2.2 _ ⟨ctx.ix,mh,mh,cd,cf.mono row.loc.2.2.2.1.1⟩
  have fix := fixes_transitive Z ctx.iso ctx.tp (arc.good row.loc.1).tr sub
  have zp := (lens.image.at_edge ctx.iso (fix _ zg)).mp (nj _ ((put _).mpr (.inr rfl)))
  obtain ⟨b,bb,ab,hb⟩ := higher Z run.sm.limit row.ab lens.hb
  obtain ⟨_,_,_,_,_,_,_,_,bg,later⟩ := run.above bb
  have left := later.sm.2.1.transitive _ bg
  have hit := lens.below arc later (left _ hb) _ zp
  exact (row.restrict arc later (left _ ab) z).mpr ⟨hit,zg⟩

end ContinuousRun

end InfinitaryCombinatorics.Jensen.Morass
