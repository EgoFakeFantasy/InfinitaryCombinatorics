import RandomDensities
import RandomFrontMeet

/-! A dense witness covers an entire cone, giving a master at the chosen start. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace RandomTree
open RandomCode CantorMass RowQuotient RandomGame YesMetaZFC.SetTheory.Internal YesMetaZFC.SetTheory.Descriptive
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M
local_alias "aux" => Miller.Poset_d pairs w B R S
local_alias "order" => TreeFactor.TreeOrder_d (M := M) Laver.test w A T S
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "pool" => Pool_d pairs w S A B T D Q E J x k N I
local_alias "spaceD" => Arena_d pairs w A Q D
local_alias "playSeq" => Play pairs w S A T B R Q N I V o σ X H U p z
local_alias "fused" => Miller.Fusion M S H q
local_alias "schedule" => M.IsSetInjectionFromTo pairs σ N w
local_alias "prepared" => Ready M w S A T Q N

/-- Read back a successor label. All three clauses are needed, even
when a single stage was used to schedule both kinds of obligations. -/
theoremₛ at_successor (hw : M.IsOmega w) (run : playSeq)
    (ij : M.SuccessorOf j i) (jk : ent j K H) (gj : ent j G U)
    (hy : M.mem y G) (c : Tag_d M y s b h) :
    (∀ v, M.mem v b → M.MemberSubset v s ∨ M.MemberSubset s v) ∧
    (∀ Y, Miller.Task_d M A T σ i Y → Laver.Barrier_d M S A Y b) ∧
    ∀ d, M.mem d Q → ent d i σ → ∃ a, M.mem a w ∧ ent a d h := by
  have hi := (hw.isOrdinal kp).transitive j (run.run.seq.input_mem_of_pairMember jk)
    i ij.predecessor_mem
  obtain_dep ⟨L,_,il⟩ := run.run.seq.2.2 i hi
  obtain_dep ⟨F,fi,_⟩ := run.labels i L il
  obtain_dep ⟨_,_,Y,d,_,_,_,want,all⟩ := run.step i j F G ij fi gj
  obtain_dep ⟨_,_,_,_,mem,_,_,_,v,q,u,_,tag',_,add,nar,bar,_⟩ := all y hy
  obtain ⟨ev,eq,eu⟩ := tag_eq tag' c
  subst v q u
  exact ⟨nar.2,fun X task => (want.1 X task).symm ▸ bar,
    fun e he ei => (want.2 e he ei).symm ▸ add d mem⟩

/-- In every refinement a single cone of the fusion is covered by a
dense witness in the hull. Keep the precise level and label for later
transfer of digit decisions. -/
theoremₛ meet_dense (hw : M.IsOmega w) (m : aux) (trees : Trees M w S A T B)
    (space : spaceD) (good : pool) (inj : schedule) (prep : prepared) (run : playSeq)
    (f : fused) (yn : M.mem Y N) (dense : Dense_set_d M A T A Y)
    (hr : M.mem r A) (rq : M.MemberSubset r q) :
    ∃ j K t b v d, ent j K H ∧ ent t b K ∧ M.mem v r ∧ M.MemberSubset t v ∧
      M.mem d N ∧ Laver.Covers_d M A v b Y d := by
  obtain_dep ⟨i,hi,yi⟩ := inj.1.2.2 Y yn
  obtain_dep ⟨j,ij,hj⟩ := hw.1.2 i hi
  have mr := trees.sub r hr
  obtain_dep ⟨K,t,b,jk,tb,tr⟩ := Miller.meets Z hw m run.run f mr rq j hj
  obtain_dep ⟨G,gj,g⟩ := run.labels j K jk
  obtain_dep ⟨y,h,hy,c⟩ := entry_tag Z g tb
  have ba := (data Z space (good y (run.sub j G gj y hy)).1 c).1
  have bar := (at_successor Z hw run ij jk gj hy c).2.1 Y ⟨yi,dense⟩
  obtain_dep ⟨C,tall,cut⟩ := Laver.descendants Z (Laver.tall Z hw m mr) tr
  obtain_dep ⟨v,hv,cover⟩ := bar C (fun x hx =>
    Laver.above Z hw m run.run f jk tb (rq x ((cut x).mp hx).1) ((cut x).mp hx).2) tall
  obtain ⟨vr,tv⟩ := (cut v).mp hv
  have bn := ((run.run.valid j K jk).1 t b tb).2.1
  obtain_dep ⟨d,dn,hit⟩ := prep.cover v b Y (((m.2.1 r).mp mr).1.1 v vr) ba
    (fun d e => (dense.1 d e).1) bn yn cover
  exact ⟨j,K,t,b,v,d,jk,tb,vr,tv,dn,hit⟩

theoremₛ master (hw : M.IsOmega w) (m : aux) (trees : Trees M w S A T B)
    (space : spaceD) (good : pool) (inj : schedule) (prep : prepared) (run : playSeq)
    (f : fused) (hq : M.mem q A) : Mstr_d M A T A N q := by
  refine ⟨hq,fun e => KP.mem_irrefl_d kp A (e ▸ hq),?_⟩
  intro Y yn dense r hr
  have rq := ((trees.le r q).mp hr.2.2).2.2
  obtain_dep ⟨j,K,t,b,v,d,jk,tb,vr,tv,dn,hd,dy,slice⟩ :=
    meet_dense Z hw m trees space good inj prep run f yn dense hr.1 rq
  obtain_dep ⟨e,he,nar,ed⟩ := cone_below Z hw m trees hr.1 hd vr
    (fun u hu vu => slice u (Laver.above Z hw m run.run f jk tb (rq u hu) (Miller.go tv vu)) vu)
  exact ⟨d,dy,dn,e,⟨he,fun a => KP.mem_irrefl_d kp A (a ▸ he),
    (trees.le e r).mpr ⟨he,hr.1,nar.1⟩⟩,(trees.le e d).mpr ⟨he,hd,ed⟩⟩

end RandomTree
end InfinitaryCombinatorics.CountableSupport
