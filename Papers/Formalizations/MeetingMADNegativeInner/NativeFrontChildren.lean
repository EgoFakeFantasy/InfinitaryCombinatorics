import Formalizations.MeetingMADNegativeInner.NativeFrontCode

namespace Formalizations.MeetingMADNegativeInner
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.SetTheory.Descriptive

universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w A U K D S T B s R : M.Domain}

variable (I : kpair_convention_l.Interpretation M) in
set_predicate PacketFrontChild_d / packetFrontChild_m (w A U K D S T B s a Q) in M using I :=
  ⟪∃ u, fseq_end_sat_l(w,u,s,a) ∧ packetFront_sat_l(w,A,U,K,D,S,T,B,u,Q)⟫

theoremₛ native_front_child_choice
    (all : ∀ a, M.mem a R → ∃ Q,
      PacketFrontChild_d pairs w A U K D S T B s a Q) :
    ∃ P F, M.IsSetFunctionFromTo pairs F R P ∧
      ∀ a Y, Entry_d M a Y F → PacketFrontChild_d pairs w A U K D S T B s a Y := by
  obtain_dep ⟨P,power⟩ := ZF.exists_powerSet zf T
  let ρ := (((((((((Definable.nilEnv w).push w).push A).push U).push K).push D).push S).push T).push B).push s
  let φ : BinarySchema 9 := {
    code := closedₛ packetFrontChild_m (.bound 10) (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have read a Y : φ.denote ρ a Y ↔ PacketFrontChild_d pairs w A U K D S T B s a Y :=
    readₛ packetFrontChild_sat_l pairs Z.1 ((ρ.push a).push Y) (.bound 10) (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨F,fn,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := R) (Y := P) (by
    intro a ar
    obtain_dep ⟨Y,u,ext,front⟩ := all a ar
    exact ⟨Y,(power Y).mpr front.2.1,(read a Y).mpr ⟨u,ext,front⟩⟩)
  exact ⟨P,F,fn,fun a Y ay => (read a Y).mp (law a Y ay)⟩

/-- This is only the arithmetic interface for replacing one charge in an
existing branch receipt. No assertion about the existence of fronts,
conditions, or forcing is included here. -/
def ReplaceBudgetAt_d (w i r : M.Domain) : Prop :=
  ∀ f, DyadicBudget_d pairs w f →
    ∃ f', DyadicBudget_d pairs w f' ∧ Entry_d M i r f' ∧
      ∀ j v, j ≠ i → (Entry_d M j v f' ↔ Entry_d M j v f)

theoremₛ native_front_join
    (hw : M.IsOmega w) (space : Fseq_space_d pairs w D S)
    (tree : Tree_d (M := M) S T) (hs : M.mem s T)
    (fnK : M.IsSetFunctionFromTo pairs K w w)
    {i k r} (hi : M.mem i w) (fs : M.IsSetFunctionFromTo pairs s i D)
    (ik : Entry_d M i k K) (card : PacketRow_d pairs w k R)
    (nonempty : ∃ a, M.mem a R) (minR : MinRich_d pairs w A U k r R)
    (subD : M.MemberSubset R D)
    (rootRank : PacketRank_d pairs w A U K D T s r)
    (change : ReplaceBudgetAt_d Z w i r)
    (all : ∀ a, M.mem a R → ∃ Q, PacketFrontChild_d pairs w A U K D S T B s a Q) :
    PacketGood_d pairs w A U K D S T B s := by
  obtain_dep ⟨P,F,fn,good⟩ := native_front_child_choice Z all
  have good' a Q (aq : Entry_d M a Q F) :
      ∃ u, Fseq_end_d pairs w u s a ∧ M.MemberSubset Q T ∧
        BudgetTree_d pairs w A U K D S Q u := by
    obtain_dep ⟨u,ext,front⟩ := good a Q aq
    exact ⟨u,ext,front.2.1,front.1⟩
  obtain_dep ⟨Q,qt,sub,sq,mem,valid,rankS,ranks,desc⟩ :=
    native_graft_rank Z hw space tree hs fn good' hi fs ik card nonempty minR subD
  have good'' a Y (ay : Entry_d M a Y F) :
      ∃ u, Fseq_end_d pairs w u s a ∧ Tree_d (M := M) S Y ∧
        M.mem u Y ∧ ∀ x, M.mem x Y → M.MemberSubset x u ∨ M.MemberSubset u x := by
    obtain_dep ⟨u,ext,front⟩ := good a Y ay
    exact ⟨u,ext,front.1.1,front.1.2.1,fun x hx => (front.1.2.2.1 x hx).2⟩
  have branchChild (g : M.Domain) (bg : PacketBranch_d pairs w D Q g) :
      ∃ a Y u, Entry_d M a Y F ∧ Fseq_end_d pairs w u s a ∧
        (∃ n, M.mem n w ∧ M.IsRestrictionOf pairs u g n) ∧
        PacketBranch_d pairs w D Y g := by
    obtain_dep ⟨a,Y,u,ay,ext,restr,branch⟩ := native_graft_branch Z hw space
      (tree.1 s hs) fn good'' mem desc bg.1 (native_branch_restriction Z hw bg)
    refine ⟨a,Y,u,ay,ext,restr,bg.1,?_⟩
    intro j hj
    obtain_dep ⟨x,_,rest⟩ := bg.2 j hj
    exact ⟨x,branch j hj x rest,rest⟩
  have budget : PacketBranchBudget_d pairs w A U K D Q s := by
    intro g bg
    obtain_dep ⟨a,Y,u,ay,ext,_,by'⟩ := branchChild g bg
    obtain_dep ⟨v,vext,front⟩ := good a Y ay
    have ev := fseq_end_rebuild_l pairs Z.1 ext vext
    subst v
    obtain_dep ⟨f,fb,law⟩ := front.1.2.2.2.2 g by'
    obtain_dep ⟨f',fb',ir,same⟩ := change f fb
    refine ⟨f',fb',?_⟩
    intro j hj x xq rest sx a' ja
    have fx := rest.isSetFunctionFromTo bg.1 ((hw.isOrdinal kp).transitive.memberSubset hj)
    by_cases eq : j=i
    · subst j
      have e := native_same_domain_subset Z fs fx sx
      subst x
      have er := fb'.1.1.2 i a' r ja ir
      subst a'
      exact rankS
    have ne : ¬ M.MemberSubset x s := by
      intro xs
      have ex := Z.1.eq_of_same_members x s (fun t => ⟨xs t,sx t⟩)
      subst x
      exact eq (Z.1.eq_of_same_members j i (fun t => (fx.2.1 t).trans (fs.2.1 t).symm))
    have xu : M.MemberSubset x u ∨ M.MemberSubset u x := by
      obtain_dep ⟨l,hl,ur⟩ := native_trunk_on_branch Z hw space front.1 by'
      have uw := (hw.isOrdinal kp).transitive.memberSubset hl
      rcases (hw.isOrdinal kp).wellOrder.linear.compare j hj l hl with e | jl | lj
      · exact Or.inl (native_restriction_mono Z bg.1
          ((hw.isOrdinal kp).transitive.memberSubset hj) rest ur (fun t ht => (e t).mp ht))
      · exact Or.inl (native_restriction_mono Z bg.1
          ((hw.isOrdinal kp).transitive.memberSubset hj) rest ur
          (((hw.isOrdinal kp).mem hl).transitive.memberSubset jl))
      exact Or.inr (native_restriction_mono Z bg.1 uw ur rest
        (((hw.isOrdinal kp).mem hj).transitive.memberSubset lj))
    have ux := native_child_contains Z hw space (qt.1 x xq) ext ne xu
    have xy := (desc a Y u ay ext x ux).mp xq
    exact packet_rank_of_desc_equal Z (fun v xv => (desc a Y u ay ext v
      (fun p hp => xv p (ux p hp))).symm) (law j hj x xy rest ux a' ((same j a' eq).mp ja))
  refine ⟨Q,⟨qt,sq,valid,ranks,budget⟩,sub,?_⟩
  intro g bg
  obtain_dep ⟨a,Y,u,ay,ext,_,by'⟩ := branchChild g bg
  obtain_dep ⟨v,vext,front⟩ := good a Y ay
  have ev := fseq_end_rebuild_l pairs Z.1 ext vext
  subst v
  obtain_dep ⟨l,hl,z,zy,zr,uz,V,vb,vt,vbt,before,vd⟩ := front.2.2 g by'
  have su := Fseq_end_d.subset_l pairs ext
  refine ⟨l,hl,z,(desc a Y u ay ext z uz).mpr zy,zr,fun p hp => uz p (su p hp),V,vb,vt,vbt,?_,?_⟩
  · intro x xq sx xz nz r' old
    by_cases xs : M.MemberSubset x s
    · have ex := Z.1.eq_of_same_members x s (fun t => ⟨xs t,sx t⟩)
      subst x
      have er := packet_rank_unique Z hw fnK old rootRank
      subst r'
      exact rankS
    have cmp := native_prefix_compare Z hw space (qt.1 x xq)
      (front.1.1.1 u front.1.2.1) (front.1.1.1 z zy) xz uz
    have ux := native_child_contains Z hw space (qt.1 x xq) ext xs cmp
    have xy := (desc a Y u ay ext x ux).mp xq
    exact packet_rank_of_desc_equal Z (fun v xv => (desc a Y u ay ext v
      (fun p hp => xv p (ux p hp))).symm) (before x xy ux xz nz r' old)
  intro x zx
  exact (desc a Y u ay ext x (fun p hp => zx p (uz p hp))).trans (vd x zx)

#print axioms native_front_child_choice
#print axioms native_front_join
end Formalizations.MeetingMADNegativeInner
