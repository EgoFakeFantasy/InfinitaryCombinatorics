import MorassWitnessTests

/-! # Club many comparisons to every top point

Start every lower schedule inside the hull. Uniform recovery
identifies each of the resulting hulls with an actual slice,
so the earlier labels are all realized simultaneously.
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

theoremₛ started_slice (h : Started_d t X) (st : Stock_d (pairs Z) ω V t)
    (cut : Slice_d X V Y) : Started_d t Y := by
  obtain ⟨e,et,q,m,g,qx⟩ := h
  have qv := (st.read et g).1
  exact ⟨e,et,q,m,g,fun _ a => (cut _).mpr ⟨qx _ a,qv _ a⟩⟩

namespace Witness
variable (lit : Witness Z ω T A κ β U L B W E s p i X Q)
include lit

theoremₛ lower_point (ab : M.mem α β) (ax : M.mem α X)
    (sm : SmallLimit_d (pairs Z) ω κ α) :
    LowerPoint_d (pairs Z) ω A κ α X i := by
  have top := lit.top
  have arc := top.arc
  have h := lit.h
  obtain ⟨V,N,D,R,F,t,m,l,d,vu⟩ := top.earlier ab sm.1
  have prime := (lit.all.2 _ (lit.sub _ ax) (.inr ab) sm.1).2.1 sm
  obtain ⟨v,mx,start⟩ := prime.read arc l d
  have vx := v.resolve_left (fun eq => KP.mem_irrefl_d (ZF.modelsKP Z) _ (eq ▸ vu))
  obtain ⟨η,hb,u⟩ := l.below arc top.sm top.loc.1 top.loc.2.1 sm.1 ab
  have hx := carrier_index arc.hw u lit.floor vu vx
  have kv := l.2.1 _ sm.1
  have kh := ((u.stage arc.hw).2.2.2 _).mpr ⟨kv,top.base.ord⟩
  have a := (lit.lower hb hx kh u l.1).restrict l.2.2.2.1
  obtain ⟨Y,cut⟩ := slice_ex Z X V
  have src := (arc.good l.1).toBasis.cut l.2.2.2.1.1
  obtain ⟨cd,cf⟩ := arc.hierarchy.down l.1 top.loc.1 vu h.1.1 h.1.2.1.2.2.2.1 vx
  have sub := top.base.ord.transitive _ lit.ik
  have my : M.MemberSubset m Y := fun _ n => (cut _).mpr ⟨mx _ n,d.1.2.2.1.2.1 _ n⟩
  have inside : Contains_d D t i m m Y :=
    ⟨fun _ n => (cut _).mpr ⟨h.1.2.1.1 _ n,d.1.2.2.1.1 _ (sub _ n)⟩,my,my,
      cd.inter src.base.shut cut,(cf.mono l.2.2.2.1.1).inter src.top.shut cut⟩
  have k := (a.recover lit.sub).slice d.1 mx cut inside src
  exact ⟨V,N,D,R,F,t,m,Y,l,d,vx,cut,k,(cut _).mpr ⟨h.2.1,kv⟩,
    k.fix_iff.mpr (fun _ n r => h.1.fix_iff.mp h.2.2.1 _ n (cut.left _ r)),
    started_slice start src.top cut,
    lit.reflect l sm (top.sm.2.1.transitive _ ab) (lit.sub _ ax) cut a⟩

theoremₛ crossing : Crossing_d (pairs Z) ω A κ β i X := by
  have top := lit.top
  have prime := (lit.all.2 _ lit.bd (.inl rfl) top.sm.1).2.1 top.sm
  have cut : Slice_d X U X :=
    fun _ => ⟨fun m => ⟨m,lit.h.1.1 _ m⟩,And.left⟩
  exact ⟨⟨lit.horizon,lit.lower_family,fun _ => lit.lower_point⟩,
    _,_,_,_,_,_,_,top.loc,top.std,lit.h.1,lit.h.2.1,lit.h.2.2.1,
    (prime.read top.arc top.loc top.std).2.2,
    lit.reflect top.loc top.sm (sub_id _) lit.bd cut lit.all.1⟩

end Witness

theoremₛ TopSpan.crossing_club (top : TopSpan Z ω T A κ β U L B W E s p) :
    ∃ C, Oc_club_d κ C ∧ ∀ i, M.mem i C → M.mem i κ ∧ M.IsLimitOrdinal i ∧
      ∃ X, Crossing_d (pairs Z) ω A κ β i X := by
  obtain ⟨C,c,read⟩ := top.witness_club
  refine ⟨C,c,?_⟩
  intro i ic
  obtain ⟨ik,il,X,h⟩ := read i ic
  obtainₛ Q, add := ⟪X ∪ {β}⟫
  have lit : Witness Z ω T A κ β U L B W E s p i X Q := ⟨top,ik,h,add⟩
  exact ⟨ik,il,X,lit.crossing⟩

end InfinitaryCombinatorics.Jensen.Morass
