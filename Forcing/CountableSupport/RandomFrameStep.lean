import RandomFrame
import RandomInduction

/-! At a strict increase of the prefix, meet the old request and prepare the next one. -/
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
theoremₛ frame_step (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hull : Hsub_d pairs w χ I N) (sys : Row_system_d pairs δ F T b)
    (prep : Parameters Z w b F T P N E J)
    (gn : M.mem γ N) (hd : ent γ D F) (hv : ent γ V T) (sub : M.MemberSubset D P)
    (earlier : ∀ j, M.mem j γ → Stage Z w b F T N E J x j)
    (bank : Stock_d M w D V Q) (qn : M.mem Q N)
    (sch : Schedule pairs w b D V N Q L W)
    {γ₀} (cof : M.IsCofinalOrdinalSequence pairs A w γ₀)
    (idx : ∀ i a, ent i a A → M.mem a N ∧ M.mem a γ)
    (hi : M.mem i w) (ij : M.SuccessorOf j i)
    (old : Frame_d pairs test inList lead (Definable.nilEnv b) w b F T D V N A L Q E J x i z) :
    ∃ t, Frame_d pairs test inList lead (Definable.nilEnv b) w b F T D V N A L Q E J x j t ∧
      Edge_d pairs lead carry (Definable.nilEnv b) w b F T D V N A L Q E J x W i z t := by
  obtain_dep ⟨y,θ,α,B,R,m,τ,K,Y,key,ia,hb,hr,iy,code,clear,name,quot,_,_,
    σ,ν,η,pivot,sk,input,cv,cy,meet,low⟩ := old
  have hw := hull.1
  obtain_dep ⟨k,ik,hk⟩ := hw.1.2 i hi
  have eq := Z.1.eq_of_same_members k j (fun t => (ik t).trans (ij t).symm)
  subst k
  obtain_dep ⟨β,bd,jb⟩ := cof.isSetFunctionFromTo.2.2 j hk
  obtain ⟨an,_⟩ := idx i α ia
  obtain ⟨bn,bg⟩ := idx j β jb
  have lt := cof.isIncreasing.2 i hi j hk ij.predecessor_mem α β ia jb
  have ab := (cof.1.1.mem bd).transitive.memberSubset lt
  obtain_dep ⟨C,S,hc,hs⟩ := prefix_rows Z sys hd bg
  have row := sys.stages α B R hb hr
  have next := sys.stages β C S hc hs
  have fin := sys.stages γ D V hd hv
  have first := sys.links α β B R C S hb hr hc hs ab
  have ord := sys.conditions.1.mem ((sys.conditions.2.2 γ).mpr ⟨D,hd⟩)
  have last := sys.links β γ C S D V hc hs hd hv (ord.transitive.memberSubset bg)
  let env := Definable.nilEnv b
  have valid := (eligible_iff Z enum onto row (row_link_comp_l zf fin.order ab first last)
    quot pivot.1 sk env).mp input
  obtain ⟨master,keep⟩ := (clear_iff Z enum onto row).mp clear
  obtain_dep ⟨_,tasks⟩ := sch.dense
  obtain_dep ⟨_,tests⟩ := sch.tests
  obtain_dep ⟨Y',_,jy⟩ := tasks.2.2 j hk
  obtain_dep ⟨U,_,iu⟩ := tests.2.2 i hi
  obtain ⟨yn,dense⟩ := sch.tasks j Y' jy
  obtain ⟨un,uq⟩ := sch.tables i U iu
  obtain_dep ⟨f,tr,can⟩ := prep.shift α B R β C S γ D V an bn gn hb hr hc hs hd hv sub last
    Q U j Y' qn bank un ((bank U).mp uq) hk yn dense
  obtain_dep ⟨P',np,reserve⟩ := (prep.read β C S bn hc hs (fun a h => sub a (last.mem a h))).2
  obtain_dep ⟨s,K',ε,ms,rest,kept,qt,tk,cut,record,_⟩ :=
    advance Z enum onto hull prep.wn prep.alpha bn ab row next first last fin.order bank np reserve
      tr can (prep.trace β C S γ D bn gn hc hs hd) (earlier β bg bn α B R C S an lt hb hr hc hs)
      master keep quot pivot.1 sk valid env
  have ns := row_name_l first pivot.1
  have nt := row_name_l first valid.1
  obtain ⟨ready,transit⟩ := read_record Z hw prep.alpha next last qt ns tk nt env record
  have plan := relay_list Z hk ij.predecessor_mem next ms.1 nt ready transit
  obtain_dep ⟨a,ss⟩ := (pairs).total s σ
  obtain_dep ⟨t,te⟩ := (pairs).total a ε
  have mv : Row_pr_move_d pairs α B R b D V N β S Y y a :=
    ⟨m,τ,s,σ,K,ν,η,code,ss,rest,pivot.1,quot,cv,cy,sk,meet,low,cut⟩
  exact ⟨t,frame Z enum onto sys jb hc hs jy last te ss ms kept qt ns tk ready plan,
    y,θ,a,ε,key,te,⟨j,α,B,R,β,C,S,Y,ij,ia,jb,hb,hr,hc,hs,iy,mv⟩,
    j,α,B,R,β,C,S,Y',U,m,τ,s,σ,ij,ia,hb,hr,jb,hc,hs,jy,iu,code,ss,pivot,record⟩

end RandomIteration
end InfinitaryCombinatorics.CountableSupport
