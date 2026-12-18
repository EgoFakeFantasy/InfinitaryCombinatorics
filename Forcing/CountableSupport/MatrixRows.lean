import MatrixSuborder
import FamilyReading

/-! Horizontal support and transport of vertical reductions in a coherent square. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Matrix
open YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "ord" => M.IsOrdinal
local_alias "order" => Cond_order_d M
local_alias "cmp" => Cmp_d M
variable {Ω : M.Domain → Prop}

/-- A limit column contains no new finite-support conditions.
This only uses the horizontal row links and the support bound,
so the description of the iterands may differ between rows. -/
theoremₛ earlier (hw : M.IsOmega w) (sys : Row_system_d pairs δ F G b)
    (supp : Row_system_supp_d pairs false w F) (lim : M.IsLimitOrdinal γ)
    (hd : ent γ D F) (hv : ent γ V G) (hp : M.mem p D) :
    ∃ α B R, M.mem α γ ∧ ent α B F ∧ ent α R G ∧ M.mem p B := by
  obtain_dep ⟨X,dom,small⟩ := supp γ D hd p hp
  have sup : M.IsUnionOf γ γ := fun x =>
    ⟨lim.2.2 x,fun ⟨a,ha,xa⟩ => lim.1.transitive a ha x xa⟩
  have row := (sys.stages γ D V hd hv).rows p hp
  obtain_dep ⟨α,ha,sub⟩ := ZF.finite_union_bound_l pairs zf hw lim.1 sup lim.2.1 small
    (fun i hi => (dom i).mp hi |>.elim fun s hs => row.domain i s hs)
  obtain_dep ⟨B,R,hb,hr⟩ := prefix_rows Z sys hd ha
  have link := sys.links α γ B R D V hb hr hd hv (lim.1.transitive.memberSubset ha)
  have self : M.IsRestrictionOf pairs p p α := ⟨row.graph,fun i s =>
    ⟨fun h => ⟨sub i ((dom i).mpr ⟨s,h⟩),h⟩,And.right⟩⟩
  obtain_dep ⟨q,hq,rest⟩ := link.restrict p hp
  exact ⟨α,B,R,ha,hb,hr,rest.eq Z.1 self ▸ hq⟩

theoremₛ common (hw : M.IsOmega w) (sys : Row_system_d pairs δ F G b)
    (supp : Row_system_supp_d pairs false w F) (lim : M.IsLimitOrdinal γ)
    (hd : ent γ D F) (hv : ent γ V G) (hp : M.mem p D) (hq : M.mem q D) :
    ∃ α B R, M.mem α γ ∧ ent α B F ∧ ent α R G ∧ M.mem p B ∧ M.mem q B := by
  obtain_dep ⟨α,B,R,ha,hb,hr,pb⟩ := earlier Z hw sys supp lim hd hv hp
  obtain_dep ⟨β,C,S,hβ,hc,hs,qc⟩ := earlier Z hw sys supp lim hd hv hq
  rcases Structure.IsOrdinal.trichotomy Z.1 (lim.1.mem ha) (lim.1.mem hβ)
    (KP.difference_exists_d kp) (KP.intersection_exists_d kp α β) with eq | lt | gt
  · exact ⟨β,C,S,hβ,hc,hs,(sys.links α β B R C S hb hr hc hs
      (fun i hi => (eq i).mp hi)).mem p pb,qc⟩
  · exact ⟨β,C,S,hβ,hc,hs,(sys.links α β B R C S hb hr hc hs
      ((lim.1.mem hβ).transitive.memberSubset lt)).mem p pb,qc⟩
  exact ⟨α,B,R,ha,hb,hr,pb,(sys.links β α C S B R hc hs hb hr
    ((lim.1.mem ha).transitive.memberSubset gt)).mem q qc⟩

/-- In a commutative square of inclusions, horizontal restriction
has the same graph in both rows. A reduction in the left column
therefore remains a reduction in the right column. -/
theoremₛ square (low : Row_link_d pairs α A T B R)
    (high : Row_link_d pairs α C S D V)
    (O : order D V D) (sub : M.MemberSubset B D)
    (hp : M.mem p A) (hx : M.mem x C)
    (red : ∀ r, M.mem r A → ent r p T → cmp C S C x r)
    (hq : M.mem q B) (qp : ent q p R) : cmp D V D x q := by
  obtain_dep ⟨r,hr,rest⟩ := low.restrict q hq
  have self : M.IsRestrictionOf pairs p p α :=
    ⟨(low.rows p hp).graph,fun i j => ⟨fun h => ⟨(low.rows p hp).domain i j h,h⟩,And.right⟩⟩
  have rp := low.mono q p r p hq (low.mem p hp) rest self qp
  obtain_dep ⟨u,ux,ur⟩ := red r hr rp
  obtain_dep ⟨v,splice⟩ := row_splice_exists_l M zf α u q
  obtain ⟨hv,vq,vu⟩ := high.splice q r u v (sub q hq) rest ux.1 ur splice
  exact ⟨v,⟨hv,nz Z hv,O.trans v u x hv (high.mem u ux.1) (high.mem x hx)
    vu ((high.order u x ux.1 hx).mpr ux.2.2)⟩,vq⟩

end Matrix
end InfinitaryCombinatorics.CountableSupport
