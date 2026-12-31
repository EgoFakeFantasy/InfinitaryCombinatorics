import SacksFrames
import BinaryFusion
import PPointPlay

/-! Selection and fusion for one fixed side of a Sacks name. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Sacks
open BinaryTree RowQuotient YesMetaZFC.SetTheory.Descriptive
variable {w A T B S p q r x y t s v u n a b i k m f g H D E J X Y L j z P F Q C W K V R G U : M.Domain}
local_alias "poset" => BinaryTree.Order pairs w B S A T false

/-- Raise the protected level before choosing a common base member.
A response through that level preserves a fork over every old node. -/
theoremₛ replies (hw : M.IsOmega w) (pos : poset) (base : PBase_d pairs w D)
    (bits : Bits M w A T H K)
    (same : ∀ q, M.mem q A → Entry_d M q R T → ∃ X, M.mem X D ∧ Possible_d M w A T H q X)
    (data : Frames pairs w B A T H R Q V J) (hl : M.mem L Q) :
    ∃ X, M.mem X D ∧ Possible_d M w Q V J L X := by
  obtain_dep ⟨n,p,hn,hp,pr,np⟩ := (data.valid L).mp hl
  obtain_dep ⟨m,hm,raise⟩ := raise_height Z hw ((pos.cond p).mp hp).1 hn
  obtain_dep ⟨X,xd,ok⟩ := menu Z hw pos base same hp pr hm
  refine ⟨X,xd,fun i hi => ?_⟩
  obtain_dep ⟨q,hq,keep,hit⟩ := combine Z hw pos bits hp hm ok hi
  obtain_dep ⟨U,mq⟩ := (pairs).total m q
  obtain ⟨_,hr,sub⟩ := (pos.edge p R).mp pr
  have qr := (pos.edge q R).mpr ⟨hq,hr,Miller.go keep.1 sub⟩
  have hu := (data.valid U).mpr ⟨m,q,hm,hq,qr,mq⟩
  refine ⟨U,hu,(data.moves U L hu hl).mpr ?_,fun x xi xx =>
    (data.answer U m q hu mq x).mpr ⟨(base.1 X xd).1 x xx,hit x xi xx⟩⟩
  intro a v b u av bu
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M mq av
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M np bu
  exact ⟨raise,keep⟩

/-- Fuse the play. For each requested bit the deciding conditions
are dense below the same final tree. -/
theoremₛ fixed_side (hw : M.IsOmega w) (pos : poset) (base : PBase_d pairs w D)
    (bits : Bits M w A T H K) (hr : M.mem R A)
    (same : ∀ q, M.mem q A → Entry_d M q R T → ∃ X, M.mem X D ∧ Possible_d M w A T H q X) :
    ∃ q, M.mem q A ∧ Entry_d M q R T ∧
      ∃ X, M.mem X D ∧ ∀ x, M.mem x X → DenseBit_d M A T H x q := by
  obtain_dep ⟨Q,V,J,data⟩ := frames Z w B A T H R
  obtain_dep ⟨o,empty,ho⟩ := hw.1.1
  obtain_dep ⟨L,code⟩ := (pairs).total o R
  have hl := (data.valid L).mpr ⟨o,R,ho,hr,bits.refl R hr,code⟩
  obtain_dep ⟨X,U,xd,fn,init,step⟩ := PPoint.play Z hw base
    (fun _ => replies Z hw pos base bits same data)
    (fun _ _ ha hb ba _ => inherit_bit Z pos data ha hb ba) hl
  have run : BinaryTree.Run pairs w B A T o A U R := by
    apply run_of_steps Z hw pos fn
    · intro I hi
      obtain_dep ⟨n,q,hn,hq,_,c⟩ := (data.valid I).mp hi
      exact ⟨n,q,hn,hq,hq,c⟩
    · intro i hi
      have eq := Z.1.eq_of_same_members i o
        (fun x => ⟨fun h => (hi x h).elim,fun h => (empty x h).elim⟩)
      subst i
      exact ⟨L,init o empty,code⟩
    intro i j I E ij ei ej n u m v nu mv
    have move := (data.moves E I (fn.output_mem_of_pairMember ej)
      (fn.output_mem_of_pairMember ei)).mp (step i j I E ij ei ej).1 m v n u mv nu
    exact ⟨move.1,move.2,fun D task => task.1.elim fun c h => (empty c h.2).elim⟩
  obtain_dep ⟨q,f,hq,qr⟩ := fusion Z hw pos run
  refine ⟨q,hq,(pos.edge q R).mpr ⟨hq,hr,qr⟩,X,xd,fun x hx v hv vq => ?_⟩
  have xw := (base.1 X xd).1 x hx
  obtain_dep ⟨j,sj,hj⟩ := hw.1.2 x xw
  obtain_dep ⟨I,_,xi⟩ := fn.2.2 x xw
  obtain_dep ⟨E,he,je⟩ := fn.2.2 j hj
  obtain_dep ⟨m,r,_,ha,_,mr⟩ := (data.valid E).mp he
  have got := ((data.answer E m r he mr x).mp ((step x j I E sj xi je).2 hx)).2
  have sub := below_all f (show Frame_d M U j m r from ⟨E,je,mr⟩)
  exact got v hv ((pos.edge v r).mpr ⟨hv,ha,Miller.go ((pos.edge v q).mp vq).2.2 sub⟩)

end Sacks
end InfinitaryCombinatorics.CountableSupport
