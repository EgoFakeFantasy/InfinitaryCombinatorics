import CantorApprox

/-! Internal sequences of open remainders with prescribed row budgets. -/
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

variable (M : Structure.{u}) in
set_predicate Move_d / move_m (w P i R S C) in M :=
  ⟪∃ b ∈ w, i ⊆ b ∧ layer_sat_l(P,R,b,C) ∧ ∀ y ∈ R, y ∉ C → y ∈ S⟫

variable (J : kpair_convention_l.Interpretation M) in
set_predicate Ready_d / ready_m (w P X f i R) in M using J :=
  ⟪open_sat_l(w,P,R) ∧ X ⊆ R ∧ ∀ k, entry_sat_l(i,k,f) → light_sat_l(w,P,k,R)⟫

variable (J : kpair_convention_l.Interpretation M) in
set_predicate Pass_d / pass_m (w P X f i R S) in M using J :=
  ⟪∀ j ∈ w, Formula.satisfies_isSuccessor_iff(j,i) → ready_sat_l(w,P,X,f,i,R) →
    ready_sat_l(w,P,X,f,j,S) ∧ ∃ C, move_sat_l(w,P,i,R,S,C)⟫

theoremₛ begin_cover (small : Null_d pairs w P X) (ff : M.IsSetFunctionFromTo pairs f w w)
    (hi : M.mem i w) : ∃ R, Ready_d pairs w P X f i R := by
  obtain_dep ⟨k,hk,ik⟩ := ff.2.2 i hi
  obtain_dep ⟨R,op,cost,sub⟩ := small.2 k hk
  exact ⟨R,op,sub,fun l il => ff.1.2 i k l ik il ▸ cost⟩

/-- Carry the unpaid open remainder to the next row. Half of the
next budget suffices for this remainder. The other half pays for
a fresh open cover so the construction restarts at every tail. -/
theoremₛ carry (hw : M.IsOmega w) (power : pow P w) (small : Null_d pairs w P X)
    (ff : M.IsSetFunctionFromTo pairs f w w) (hi : M.mem i w) (hj : M.mem j w)
    (ready : Ready_d pairs w P X f i R) :
    ∃ S, Ready_d pairs w P X f j S ∧ ∃ C, Move_d M w P i R S C := by
  obtain_dep ⟨k,hk,jk⟩ := ff.2.2 j hj
  obtain_dep ⟨l,s,hl⟩ := hw.1.2 k hk
  obtain_dep ⟨U,op,cost,sub⟩ := small.2 l hl
  obtain_dep ⟨b,hb,ib,cheap⟩ := approximate Z hw power hi hl R
  obtain_dep ⟨C,layerC⟩ := layer Z P R b
  obtainₛ V,cut := ⟪y ∈ R | y ∉ C⟫
  have vo := open_diff Z hw ready.1 (clopen_layer hb layerC) cut
  have vl : Light_d pairs w P l V := fun A cl av =>
    cheap C layerC A cl (fun x h => ((cut x).mp (av x h)).1) (fun x h => ((cut x).mp (av x h)).2)
  obtainₛ S,un := ⟪U ∪ V⟫
  refine ⟨S,⟨open_union op vo un,fun x h => (un x).mpr (.inl (sub x h)),?_⟩,
    C,b,hb,ib,layerC,fun y yr yc => (un y).mpr (.inr ((cut y).mpr ⟨yr,yc⟩))⟩
  intro m jm
  have eq := ff.1.2 j k m jk jm
  subst m
  exact light_pair Z hw power hl s.predecessor_mem op vo cost vl (fun x => (un x).mp)

theoremₛ residuals (hw : M.IsOmega w) (power : pow P w) (small : Null_d pairs w P X)
    (ff : M.IsSetFunctionFromTo pairs f w w) (qp : pow Q P) :
    ∃ H, M.IsSetFunctionFromTo pairs H w Q ∧
      (∀ i, M.mem i w → ∀ R, ent i R H → Ready_d pairs w P X f i R) ∧
      ∀ i j R S, M.SuccessorOf j i → ent i R H → ent j S H → ∃ C, Move_d M w P i R S C := by
  let ρ := ((((Definable.nilEnv w).push w).push P).push X).push f
  let φ : UnarySchema (4+2) := {
    code := closedₛ pass_m (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel i R S : φ.denote ((ρ.push i).push R) S ↔ Pass_d pairs w P X f i R S :=
    readₛ pass_sat_l pairs Z.1 (((ρ.push i).push R).push S)
      (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨o,empty,ho⟩ := hw.1.1
  obtain_dep ⟨U,first⟩ := begin_cover Z small ff ho
  have uq := (qp U).mpr first.1.1
  obtain_dep ⟨H,fn,init,step⟩ := ZFC.indexed_choice_l pairs Z φ ρ hw uq (by
    intro i R hi _
    by_cases h : Ready_d pairs w P X f i R
    · obtain_dep ⟨j,s,hj⟩ := hw.1.2 i hi
      obtain_dep ⟨S,good,move⟩ := carry Z hw power small ff hi hj h
      refine ⟨S,(qp S).mpr good.1.1,(rel i R S).mpr ?_⟩
      intro l _ sl _
      exact ⟨s.eq Z.1 sl ▸ good,move⟩
    exact ⟨U,uq,(rel i R U).mpr fun _ _ _ r => (h r).elim⟩)
  have all : ∀ i, M.mem i w → ∀ R, ent i R H → Ready_d pairs w P X f i R := by
    apply hw.induction (fun i => ∀ R, ent i R H → Ready_d pairs w P X f i R)
    · obtainₛ A,cut := ⟪i ∈ w | ∀ R, entry_sat_l(i,R,H) → ready_sat_l(w,P,X,f,i,R)⟫ using pairs
      exact ⟨A,cut⟩
    · intro a ea R ar
      have eq := Z.1.eq_of_same_members a o (fun x => iff_of_false (ea x) (empty x))
      subst a
      exact fn.1.2 o U R (init o empty) ar ▸ first
    intro i hi ih j s S js
    obtain_dep ⟨R,_,ir⟩ := fn.2.2 i hi
    exact ((rel i R S).mp (step i j R S s ir js) j
      (fn.input_mem_of_pairMember js) s (ih R ir)).1
  refine ⟨H,fn,all,?_⟩
  intro i j R S s ir js
  exact ((rel i R S).mp (step i j R S s ir js) j
    (fn.input_mem_of_pairMember js) s (all i (fn.input_mem_of_pairMember ir) R ir)).2

end CantorMass
end InfinitaryCombinatorics.CountableSupport
