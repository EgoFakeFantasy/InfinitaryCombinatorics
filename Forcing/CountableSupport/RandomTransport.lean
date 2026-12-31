import RandomReindex
import TraceExtension
import RandomShift

/-! Reindex member trials without assuming the sequence is an old real. -/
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
/-- The input trial and the projected trial are related by a single
old graph f. At an input in N, all the output data are in N. -/
structure Transport (w b J N β C S D V Q U i Y f : M.Domain) : Prop where
  funcF : M.IsSetFunction pairs f
  member : M.mem f N
  move : ∀ z p H l, tagged z p H l → M.mem p D → M.mem H Q → M.mem l w →
    ∃ m K j d y v T t, M.mem m C ∧ M.IsRestrictionOf pairs m p β ∧
      M.mem T Q ∧ Insert_d M J l H U T ∧ M.SuccessorOf j l ∧ Decisions_d M w C S K ∧
      Context_d M d w C D V T p j i Y ∧ tagged v m K j ∧ tagged y v T t ∧
      ent z y f ∧ Pledge_d (M := M) aPlan (Definable.nilEnv b) b C S m d K t

theoremₛ transport (key : Context_d M a β C S D V Q U i Y)
    (hull : Hsub_d pairs w χ I N) (cn : M.mem c N)
    (data : ShiftMap_d pairs aPlan (Definable.nilEnv b) w b J a c) :
    ∃ W f, KPair_d M c W f ∧ (∀ z, M.mem z W ↔ Input_d M w D Q z) ∧
      Transport Z w b J N β C S D V Q U i Y f := by
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,key',W,f,code,box,fn,sel⟩ := data
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := context_coords key key'
  refine ⟨W,f,code,box,fn,(hull_coords Z hull cn code).2,?_⟩
  intro z p H l input hp hq hl
  obtain_dep ⟨y,zy,_,_,_,_,_,_,_,_,_,key'',_,_,_,input',m,hm,rest,T,ht,mix,
    j,K,d,v,t,succ,dec,ctx,vk,yk,plan⟩ := sel z ((box z).mpr ⟨p,hp,H,hq,l,hl,input⟩)
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := context_coords key key''
  obtain ⟨rfl,rfl,rfl⟩ := tag_eq input input'
  exact ⟨m,K,j,d,y,v,T,t,hm,rest,ht,mix,succ,dec,ctx,vk,yk,zy,plan⟩

def CanShift (w b B R D Q N f : M.Domain) : Prop :=
  ∀ m, Mstr_d M B R B N m → ∀ Ω, Generic_d M B R B Ω → Ω m →
    let L := extension_l M zf B R B Ω
    ∀ (ez : L.Models ZFC) (e : M.Domain → L.Domain),
      (∀ a t, Check_d M b a t → Qval_d M B R B Ω t (e a)) →
      (∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y) → Function.Injective e →
      ∀ F, Ng_mem_d M B R B Ω N F → (∃ W, L.IsSetFunctionFromTo (pairing ez) F (e w) W) →
      (∀ n, M.mem n w → ∃ p H l, M.mem p D ∧ M.mem H Q ∧ M.mem l w ∧ Trial M e F n p H l) →
      ∃ G, Ng_mem_d M B R B Ω N G ∧ Reindex_d (pairing ez) (e w) (e f) F G

theoremₛ can_shift (hull : Hsub_d pairs w χ I N) (closed : PairClosed M K)
    (sel : Chooser Z postcompose K b d) (dn : M.mem d N)
    (row : Row_stage_d M α B R b)
    (bn : Inside M K N B) (rn : Inside M K N R) (wn : Inside M K N w)
    (wn' : Inside M K N W) (fn : Inside M K N f)
    (box : ∀ z, M.mem z W ↔ Input_d M w D Q z)
    (tr : Transport Z w b J N β C S D V Q U i Y f)
    (lift : Hlift_d M w δ F T b χ I N u v)
    (ad : M.mem α δ) (an : M.mem α N) (hb : ent α B F) (hr : ent α R T) :
    CanShift Z w b B R D Q N f := by
  intro m master Ω gen gm L ez e chk all inj X xn seq entries
  obtain_dep ⟨I',N',inner,ng⟩ := lifted_trace Z row gen master gm lift ad an hb hr e chk
  obtain_dep ⟨_,sx⟩ := seq
  apply hull_reindex Z hull closed sel dn row gen bn rn wn wn' fn ez e chk all inner ng xn
    ⟨sx.1,sx.2.1,?_⟩
  · intro k hk
    obtain ⟨n,hn,rfl⟩ := (all w k).mp hk
    obtain_dep ⟨p,H,l,hp,hq,hl,z,tag,nz⟩ := entries n hn
    obtain_dep ⟨_,_,_,_,y,a,r,t,_,_,_,_,_,_,_,_,yk,zy,_⟩ := tr.move z p H l tag hp hq hl
    exact ⟨e a,e z,e y,e r,e t,nz,(image_entry_iff_l e inj all (KP.exists_pair kp)
      ez.1 z y f).mp zy,image_tag e all yk⟩
  intro k hk
  obtain ⟨n,hn,rfl⟩ := (all w k).mp hk
  obtain_dep ⟨p,H,l,hp,hq,hl,z,tag,nz⟩ := entries n hn
  exact ⟨e z,(image_member_l e inj all).mpr ((box z).mpr ⟨p,hp,H,hq,l,hl,tag⟩),nz⟩

end RandomIteration
end InfinitaryCombinatorics.CountableSupport
