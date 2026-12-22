import Formalizations.UniversalNull.LocalEscape

/-! Slot reading along a full membership embedding. Only the one
slalom being tested has to be read in this particular extension. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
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
open Birth Guardrail.Prediction
variable {C O N v u o : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "fin" => Finite_d pairs w
local_alias "prod" => M.IsCartesianProduct pairs
variable {N' : Structure.{u}} (Z' : N'.Models ZFC)
    (e : M.Domain → N'.Domain) (inj : Function.Injective e)
    (all : ∀ a y, N'.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (hw : M.IsOmega w) (nat : N'.IsOmega (e w))
local_alias "mem" => image_member_l e inj all
local_alias "edge" => image_entry_iff_l e inj all (KP.exists_pair kp) Z'.1

include Z Z' inj all hw nat in
theoremₛ reflect_slot (lim : RowLimit_d (pairing Z') (e s) (e w)) :
    RowLimit_d pairs s w := by
  intro n hn
  obtain_dep ⟨Y,le,cap⟩ := lim (e n) ((mem).mpr hn)
  let v := e w
  obtainₛ X,cut := ⟪i ∈ v | i ∈ Y⟫
  have sub : N'.MemberSubset X (e w) := fun i h => ((cut i).mp h).1
  have bound := CantorMass.trans Z' (inc Z' (fun i h => ((cut i).mp h).2)) le
  obtain_dep ⟨B,_,fin,rfl⟩ := Mad.Blocks.finite_pull Z Z' e inj all hw nat sub
    ⟨e n,(mem).mpr hn,bound⟩
  refine ⟨B,(RandomCode.finite_le Z Z' e inj all hw nat fin).mp bound,?_⟩
  intro i hi ni
  exact (mem).mp ((cut (e i)).mpr ⟨(mem).mpr hi,cap (e i) ((mem).mpr hi)
    ((edge n i s).mp ni)⟩)

include Z Z' inj all hw nat in
theoremₛ pass_slot (old : OldEscape_d pairs A w)
    (lim : RowLimit_d (pairing Z') (e s) (e w)) :
    ∃ g, N'.mem g (e A) ∧ ∀ k, N'.mem k (e w) → ∃ n, N'.mem n (e w) ∧
      ¬ N'.mem n k ∧ ∃ i, N'.mem i (e w) ∧ Entry_d N' n i g ∧ ¬ Entry_d N' n i (e s) := by
  obtain_dep ⟨g,hg,skip⟩ := old.2 s (reflect_slot Z Z' e inj all hw nat lim)
  refine ⟨e g,(mem).mpr hg,?_⟩
  intro j hj
  obtain_dep ⟨k,hk,rfl⟩ := (all w j).mp hj
  obtain_dep ⟨n,hn,nk,i,hi,yes,no⟩ := skip k hk
  exact ⟨e n,(mem).mpr hn,fun h => nk ((mem).mp h),e i,(mem).mpr hi,
    (edge n i g).mp yes,fun h => no ((edge n i s).mpr h)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
