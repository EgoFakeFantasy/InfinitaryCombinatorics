import Formalizations.UniversalNull.LaneOverwrite

/-! An internal injection. Its input consists of an independent n-bit
word, k extra bits, and one m-bit word of the preimage. Its output
is one unrestricted n-bit word and one overwritten m-bit word. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}

variable {A B C E F G H I J K L S U W Y v u z : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs

open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
variable {N O e o : M.Domain}

open InfinitaryCombinatorics.Formalizations.UniversalNull.Insertion
open Guardrail.Prediction
open YesMetaZFC.SetTheory.Internal

variable {Q f' g' : M.Domain}

variable (M : Structure.{u}) in
set_predicate Packet_d / packet_m (w f r d n m J a b) in M :=
  ⟪∃ z i y x s t e l u c v,
    kpair_sat_l(a,z,v) ∧ kpair_sat_l(v,i,y) ∧ z ⊆ n ∧ y ⊆ m ∧ entry_sat_l(y,x,f) ∧
    CantorMass.agree_sat_l(d,s,z) ∧ CantorMass.agree_sat_l(n,t,x) ∧
    kpair_sat_l(e,s,i) ∧ kpair_sat_l(l,e,t) ∧ entry_sat_l(l,u,J) ∧
    overwrite_sat_l(w,f,r,d,n,m,y,z,c) ∧ kpair_sat_l(b,u,c)⟫

variable (py : pow P w) (both : Twin_d pairs w P f g)
    (nw : M.MemberSubset n w) (rm : M.MemberSubset r m) (back : Modulus_d M g d r)
    (ahead : Modulus_d M f m n)
variable (law : ∀ y, M.mem y P → ∀ j, M.mem j w → ¬ M.mem j d →
    ∃ u, M.mem u w ∧ Copies_d M f r y j u)
    (mw : M.MemberSubset m w) (inj : M.IsSetInjectionFromTo pairs J I U)

include py both nw rm back ahead law mw inj in
theoremₛ packet_inj (h : Packet_d M w f r d n m J a b) (h' : Packet_d M w f r d n m J p b) :
    a = p := by
  obtain_dep ⟨z,i,y,x,s,t,e,l,u,c,v,az,vi,zn,ym,yx,sz,tx,es,le,lu,ov,bu⟩ := h
  obtain_dep ⟨z',i',y',x',s',t',e',l',u',c',v',pz,vi',zn',ym',yx',sz',tx',es',le',lu',ov',bu'⟩ := h'
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M bu bu'
  have el := inj.2 l l' u lu lu'
  subst l'
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M le le'
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M es es'
  have hy := (py y).mpr fun j h => mw j (ym j h)
  have hy' := (py y').mpr fun j h => mw j (ym' j h)
  have eq := recover_input Z py both nw rm back hy hy' ym ym' yx yx' (link (flip tx) tx') ov ov'
  subst y'
  have eq := recover_word Z py both nw rm ahead hy (law y hy) zn zn' (link (flip sz) sz') ov ov'
  subst z'
  have eq := (pairs).unique vi vi'
  subst v'
  exact (pairs).unique az pz

local_alias "prod" => M.IsCartesianProduct pairs
include py both nw back inj in
theoremₛ packet_exists (pre : Pre_d M P f X Y) (dec : Decided_d M P X n)
    (pd : pow D d) (pu : pow U n) (pv : pow V m)
    (wa : Words_d M n X A) (wb : Words_d M m Y B)
    (de : prod L D E) (la : prod I L A) (eb : prod S E B)
    (us : prod K U S) (uv : prod T U V) (ha : M.mem a K) :
    ∃ b, M.mem b T ∧ Packet_d M w f r d n m J a b := by
  obtain_dep ⟨z,hz,v,hv,az⟩ := (us a).mp ha
  obtain_dep ⟨i,hi,y,hy,vi⟩ := (eb v).mp hv
  obtain ⟨yy,ym⟩ := (wb y).mp hy
  obtain_dep ⟨yp,x,xx,yx⟩ := (pre y).mp yy
  obtain_dep ⟨s,_,sd,_,_,ps⟩ := decompose Z d z
  obtain_dep ⟨t,_,tn,_,_,pt⟩ := decompose Z n x
  have tp := (py t).mpr fun j h => nw j (tn j h)
  have ta := (wa t).mpr ⟨dec x xx t tp (flip (patch_on pt)),tn⟩
  obtain_dep ⟨e,es⟩ := (pairs).total s i
  obtain_dep ⟨l,le⟩ := (pairs).total e t
  have el := (de e).mpr ⟨s,(pd s).mpr sd,i,hi,es⟩
  obtain_dep ⟨u,hu,lu⟩ := inj.1.2.2 l ((la l).mpr ⟨e,el,t,ta,le⟩)
  obtain_dep ⟨c,ov⟩ := overwrite Z py both nw back yp m z
  obtain_dep ⟨b,bu⟩ := (pairs).total u c
  exact ⟨b,(uv b).mpr ⟨u,hu,c,(pv c).mpr ov.1,bu⟩,z,i,y,x,s,t,e,l,u,c,v,az,vi,
    (pu z).mp hz,ym,yx,patch_on ps,patch_on pt,es,le,lu,ov,bu⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
