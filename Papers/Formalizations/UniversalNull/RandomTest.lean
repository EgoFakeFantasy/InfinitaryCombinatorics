import Formalizations.UniversalNull.PrefixNull
import Formalizations.UniversalNull.CompactValue

/-! A light open test is met outside it on any prescribed key.
The positive condition is the prefixed closed complement, so its
interpretation on new points is determined by its old prefix tree. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "fn" => M.IsSetFunctionFromTo pairs
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {I U J F G H K A S z B E Y W L Q : M.Domain}
variable {N O C e o u v : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
variable {α β γ δ : M.Domain}
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
open RandomInput Guardrail.Prediction

variable (hw : M.IsOmega w) (py : M.IsPowerSetOf P w)
include hw py

theoremₛ slice_closed (hn : M.mem n w) (cl : Closed_d M w P A)
    (slice : Slice_d pairs w P n a A B) : Closed_d M w P B := by
  refine ⟨fun y h => ((slice y).mp h).1,?_⟩
  intro y hy out
  by_cases ag : Agree_d M n a y
  · obtain_dep ⟨x,hx,xy⟩ := strip Z hw py ag
    obtain_dep ⟨m,hm,no⟩ := cl.2 x hx (fun xa => out ((slice y).mpr ⟨hy,x,xa,xy⟩))
    obtain_dep ⟨l,ln,_⟩ := ZF.ordinalAddition_existsUnique zf pairs n ((hw.isOrdinal kp).mem hm)
    refine ⟨l,ZF.ordinalAddition_mem_omega zf pairs hw hn hm ln,?_⟩
    intro z _ yz zb
    obtain_dep ⟨_,u,ua,uz⟩ := (slice z).mp zb
    exact no u (cl.1 u ua) ((agreement Z hw hn hm ln xy uz).mpr yz) ua
  refine ⟨n,hn,?_⟩
  intro z _ yz zb
  obtain_dep ⟨_,_,_,uz⟩ := (slice z).mp zb
  exact ag (link uz.1 (flip yz))

theoremₛ slice_tree (hn : M.mem n w)
    (prefixes : ∀ v, M.mem v B → ∃ u, M.mem u A ∧ Attach_d pairs w n a u v)
    (hit : InTree_d M w B y) :
    ∃ x, M.mem x P ∧ Attach_d pairs w n a x y ∧ InTree_d M w A x := by
  obtain_dep ⟨v,vb,yv⟩ := hit n hn
  obtain_dep ⟨_,_,uv⟩ := prefixes v vb
  obtain_dep ⟨x,hx,xy⟩ := strip Z hw py (link uv.1 (flip yv))
  refine ⟨x,hx,xy,?_⟩
  intro m hm
  obtain_dep ⟨l,ln,_⟩ := ZF.ordinalAddition_existsUnique zf pairs n ((hw.isOrdinal kp).mem hm)
  obtain_dep ⟨z,zb,yz⟩ := hit l (ZF.ordinalAddition_mem_omega zf pairs hw hn hm ln)
  obtain_dep ⟨u,ua,uz⟩ := prefixes z zb
  exact ⟨u,ua,(agreement Z hw hn hm ln xy uz).mpr yz⟩

theoremₛ test_condition (random : Full_d pairs w P D V) (hi : M.mem i j)
    (hr : M.mem j r) (hrw : M.mem r w)
    (op : CantorMass.Open_d M w P O) (lt : Light_d pairs w P r O) (hk : M.mem k w) :
    ∃ A B n, (∀ x, M.mem x A ↔ M.mem x P ∧ ¬ M.mem x O) ∧
      Closed_d M w P A ∧ M.mem n w ∧ M.SuccessorOf n k ∧
      Slice_d pairs w P n k A B ∧ Closed_d M w P B ∧ M.mem B D := by
  obtainₛ A,cut := ⟪x ∈ P | x ∉ O⟫
  have cl : Closed_d M w P A := by
    refine ⟨fun x h => ((cut x).mp h).1,?_⟩
    intro x hx no
    obtain_dep ⟨m,hm,inside⟩ := op.2 x (Classical.byContradiction fun n => no ((cut x).mpr ⟨hx,n⟩))
    exact ⟨m,hm,fun y hy xy ya => ((cut y).mp ya).2 (inside y hy xy)⟩
  have pos : ¬ Null_d pairs w P A := by
    intro nul
    obtain_dep ⟨U,ou,lu,au⟩ := nul.2 r hrw
    obtain_dep ⟨W,ew,un⟩ := error_add Z hw py hrw hr ⟨op,lt⟩ ⟨ou,lu⟩
    apply full_large Z hw py hi
    apply ew.2 P (CantorMass.full hw P)
    intro x hx
    by_cases xo : M.mem x O
    · exact (un x).mpr (.inl xo)
    exact (un x).mpr (.inr (au x ((cut x).mpr ⟨hx,xo⟩)))
  obtain_dep ⟨n,sn,hn⟩ := hw.1.2 k hk
  obtain_dep ⟨B,slice⟩ := slice_exists Z w P n k A
  have cb := slice_closed Z hw py hn cl slice
  exact ⟨A,B,n,cut,cl,hn,sn,slice,cb,(random.1 B).mpr ⟨measurable_closed Z hw random cb,
    fun nul => pos ((null_slice Z hw py hn cl.1 slice).mpr nul)⟩⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
