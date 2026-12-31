import RandomAnchors
import RandomMatching

/-! The base of backward propagation at any internal finite cutoff. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace RandomIteration
open RandomCode RandomTree CantorMass RowQuotient RandomGame YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs

local_alias "mark" => Bounding.Mark_d M
local_alias "tagged" => RandomTree.Tag_d M
variable {Ω : M.Domain → Prop}
local_alias "later" => extension_l M zf B R B Ω
namespace Aligned
variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (a₀ : Aligned Z w b δ F T γ D V N A L Q E J x W G H q)
include onto a₀

/-- Once the designated index is above the requested cutoff,
the interval to check is empty. The nontrivial content is that the
specific trial really is in the final filter. -/
theoremₛ late (iz : ent i z G) (key : KPair_d M z y θ)
    (ui : M.mem u i) (di : M.MemberSubset d i) :
    Succeeds Z w b D V Q E J x d q θ := by
  obtain_dep ⟨_,seq⟩ := a₀.run.funcG
  have hi := seq.input_mem_of_pairMember iz
  obtain_dep ⟨j,ij,hj⟩ := a₀.hw.1.2 i hi
  obtain_dep ⟨t,_,jt⟩ := seq.2.2 j hj
  obtain_dep ⟨y',θ',a,ε,zy,ta,_,j',α,B,R,β,C,S,_,_,m,τ,s,σ,ij',ia,hb,hr,jb,hc,hs,_,_,
    code,cs,pivot,_⟩ := a₀.run.edge i j z t ij iz jt
  have jj := ij.eq Z.1 ij'
  subst j'
  obtain ⟨yy,tt⟩ := kpair_injective_l M zy key
  subst y' θ'
  obtain_dep ⟨link,qm,name,_,K,quot,hit,input⟩ := at_frame Z a₀ iz key ia hb hr code
  obtain_dep ⟨_,_,_,take,_⟩ := at_frame Z a₀ jt ta jb hc hs cs
  have row := a₀.sys.stages α B R hb hr
  have fin := a₀.sys.stages γ D V a₀.hd a₀.hv
  let env := Definable.nilEnv b
  have valid := (eligible_iff Z enum onto row link quot name hit env).mp input
  intro U gen gq X e chk F' vf
  obtain_dep ⟨r,gr,vr⟩ := take U gen gq e chk
  obtain_dep ⟨ι,pr⟩ := prefix_model Z row.order fin.order link gen
  let P := fun p => M.mem p B ∧ U p
  have pm : P m := ⟨hit.1,gen.upward q m gq (link.mem m hit.1) qm⟩
  obtain_dep ⟨b',val,all,inj⟩ := check_map_l row.order zf pr.generic
    (pr.generic.upward m b pm row.base (row.top m hit.1))
  obtain_dep ⟨c,_,_,vc⟩ := read_quotient Z row link quot name hit pr.generic pm b' val
  have vp := descend_check Z row pr b' val e chk pivot.1 vr
  obtain_dep ⟨F₀,v₀⟩ := name_value_l (R := R) (z := B) (U := P) valid.1
  have eq := qval_unique_l (pr.names _ θ v₀) vf
  subst F'
  obtain_dep ⟨_,⟨_,fn⟩,slots⟩ := valid.2 P pr.generic pm pr.zfc b' val c vc F₀ v₀
  obtain_dep ⟨p,T,l,_,_,_,hq,_,hl,trial⟩ := slots i hi
  have lead' := read_pivot Z row env pivot pr.generic pm pr.zfc b' val vc v₀ vp
  have same := inj (lead_unique pr.zfc fn.1 lead' (.inr ⟨b' u,(image_member_l b' inj all).mpr ui,
    b' T,b' l,(at_iff Z pr.zfc b' all F₀ i p T l).mpr trial⟩))
  subst r
  exact ⟨i,p,T,l,hi,gr,hq,hl,trial_up pr.zfc (preserves_zfc_l fin.order Z gen) b' e ι
    pr.injective pr.full (fixes_checks Z row pr b' val e chk) trial,
    fun _ _ _ _ a ha ai => (ai (di a ha)).elim⟩
end Aligned

end RandomIteration
end InfinitaryCombinatorics.CountableSupport
