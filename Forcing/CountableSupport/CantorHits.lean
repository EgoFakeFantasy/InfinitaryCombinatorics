import CantorResidual

/-! Every retained cylinder is hit on every tail, by internal induction. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace CantorMass
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M

include Z in
theoremₛ keep (hw : M.IsOmega w) (xp : M.mem x P) (hn : M.mem n w)
    (near : Inside_d M P R n x) (mv : Move_d M w P i R S C)
    (miss : ¬ M.mem x C) : Inside_d M P S n x := by
  obtain_dep ⟨b,hb,_,layerC,next⟩ := mv
  have bn : M.MemberSubset b n := by
    rcases (hw.isOrdinal kp).compare_eq_l Z.1 hb hn with eq | lt | gt
    · exact eq ▸ fun _ h => h
    · exact ((hw.isOrdinal kp).mem hn).transitive.memberSubset lt
    have nb := ((hw.isOrdinal kp).mem hb).transitive.memberSubset gt
    exact (miss ((layerC x).mpr ⟨xp,fun y hy e => near y hy (trim nb e)⟩)).elim
  intro y hy h
  apply next y (near y hy h)
  intro yc
  exact miss ((layerC x).mpr ⟨xp,fun z hz e =>
    ((layerC y).mp yc).2 z hz (link (flip (trim bn h)) e)⟩)

include Z in
/-- A point missing all subsequent payments retains a whole cylinder
in each remainder. Once the cut level reaches its length it must be paid. -/
theoremₛ hits (hw : M.IsOmega w) (xp : M.mem x P)
    (fn : M.IsSetFunctionFromTo pairs H w Q)
    (op : ∀ i, M.mem i w → ∀ R, ent i R H → Open_d M w P R ∧ M.mem x R)
    (pay : ∀ i j R S, M.SuccessorOf j i → ent i R H → ent j S H →
      ∃ C, ent i C F ∧ Move_d M w P i R S C)
    (hk : M.mem k w) : Tail_d M w F k x := by
  apply Classical.byContradiction
  intro no
  obtain_dep ⟨R,_,kr⟩ := fn.2.2 k hk
  obtain_dep ⟨o,xr⟩ := op k hk R kr
  obtain_dep ⟨n,hn,near⟩ := o.2 x xr
  have ord := hw.isOrdinal kp
  have base i (e : i = k) V (iv : ent i V H) : Inside_d M P V n x := by
    subst i
    exact fn.1.2 k R V kr iv ▸ near
  have all : ∀ i, M.mem i w → M.MemberSubset k i → ∀ V, ent i V H → Inside_d M P V n x := by
    apply hw.induction (fun i => M.MemberSubset k i → ∀ V, ent i V H → Inside_d M P V n x)
    · obtainₛ A,cut := ⟪i ∈ w | k ⊆ i → ∀ V, entry_sat_l(i,V,H) → inside_sat_l(P,V,n,x)⟫
      exact ⟨A,cut⟩
    · intro a empty ka
      exact base a (Z.1.eq_of_same_members a k (fun y => ⟨fun h => (empty y h).elim,ka y⟩))
    intro i hi ih j s kj S js
    by_cases ik : M.mem i k
    · apply base j _ S js
      refine Z.1.eq_of_same_members j k (fun y => ⟨fun h => ?_,kj y⟩)
      rcases (s y).mp h with yi | eq
      · exact (ord.mem hk).transitive i ik y yi
      exact (Z.1.eq_of_same_members y i eq).symm ▸ ik
    have ki : M.MemberSubset k i := by
      rcases ord.compare_eq_l Z.1 hk hi with eq | lt | gt
      · exact eq ▸ fun _ h => h
      · exact (ord.mem hi).transitive.memberSubset lt
      exact (ik gt).elim
    obtain_dep ⟨V,_,iv⟩ := fn.2.2 i hi
    obtain_dep ⟨C,ic,mv⟩ := pay i j V S s iv js
    exact keep Z hw xp hn (ih ki V iv) mv (fun xc => no ⟨i,hi,ik,C,ic,xc⟩)
  obtain_dep ⟨i,hi,ki,ni⟩ := join_nat Z hw hk hn
  obtain_dep ⟨j,s,hj⟩ := hw.1.2 i hi
  obtain_dep ⟨V,_,iv⟩ := fn.2.2 i hi
  obtain_dep ⟨S,_,js⟩ := fn.2.2 j hj
  obtain_dep ⟨C,ic,b,_,ib,layerC,_⟩ := pay i j V S s iv js
  exact no ⟨i,hi,fun h => KP.mem_irrefl_d kp i (ki i h),C,ic,
    (layerC x).mpr ⟨xp,fun y hy e => all i hi ki V iv y hy (trim (fun t h => ib t (ni t h)) e)⟩⟩

end CantorMass
end InfinitaryCombinatorics.CountableSupport
