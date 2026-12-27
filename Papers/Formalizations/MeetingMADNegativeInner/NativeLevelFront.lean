import Formalizations.MeetingMADNegativeInner.NativeLevelGraft
import Formalizations.MeetingMADNegativeInner.NativeBudgetReplace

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
variable {w A U K D S T B s j L Q : M.Domain}

/- The actual front relation, strengthened by exact preservation of
every successor row below a chosen internal finite level. -/
variable (I : kpair_convention_l.Interpretation M) in
set_predicate PacketLevelFront_d / packetLevelFront_m (w A U K D S T B s j Q) in M using I :=
  ⟪budgetTree_sat_l(w,A,U,K,D,S,Q,s) ∧ Q ⊆ T ∧
    (∀ x ∈ Q, s ⊆ x → ∀ i ∈ j,
      Formula.satisfies_isFunctionFromTo_iff(x,i,D) →
        ∀ a y, fseq_end_sat_l(w,y,x,a) → (y ∈ Q ↔ y ∈ T)) ∧
    ∀ g, packetBranch_sat_l(w,D,Q,g) →
      ∃ n ∈ w, n ∉ j ∧ ∃ u ∈ Q, Formula.satisfies_isRestriction_iff(u,g,n) ∧ s ⊆ u ∧
        ∃ Y ∈ B, Y ⊆ T ∧ budgetTree_sat_l(w,A,U,K,D,S,Y,u) ∧
          (∀ x ∈ Q, s ⊆ x → x ⊆ u → ¬ u ⊆ x →
            ∀ r, packetRank_sat_l(w,A,U,K,D,T,x,r) →
              packetRank_sat_l(w,A,U,K,D,Q,x,r)) ∧
          (∀ x, u ⊆ x → (x ∈ Q ↔ x ∈ Y))⟫

theoremₛ native_front_base {T₀}
    (sub : M.MemberSubset T₀ T)
    (same : ∀ x, M.mem x T₀ → M.MemberSubset s x →
      ∀ r, PacketRank_d pairs w A U K D T x r →
        PacketRank_d pairs w A U K D T₀ x r)
    (front : PacketFront_d pairs w A U K D S T₀ B s Q) :
    PacketFront_d pairs w A U K D S T B s Q := by
  have qT : M.MemberSubset Q T := fun x hx => sub x (front.2.1 x hx)
  refine ⟨front.1,qT,?_⟩
  intro g bg
  obtain_dep ⟨n,hn,u,uq,ur,su,Y,yb,yt,bt,before,desc⟩ := front.2.2 g bg
  refine ⟨n,hn,u,uq,ur,su,Y,yb,(fun x hx => sub x (yt x hx)),bt,?_,desc⟩
  intro x xq sx xu nx r old
  exact before x xq sx xu nx r (same x (front.2.1 x xq) sx r old)

theoremₛ native_level_choice
    (all : ∀ x, M.mem x L → ∃ Q, PacketFront_d pairs w A U K D S T B x Q) :
    ∃ P F, M.IsSetFunctionFromTo pairs F L P ∧
      ∀ x Y, Entry_d M x Y F → PacketFront_d pairs w A U K D S T B x Y := by
  obtain_dep ⟨P,pow⟩ := ZF.exists_powerSet zf T
  let ρ := ((((((((Definable.nilEnv w).push w).push A).push U).push K).push D).push S).push T).push B
  let φ : BinarySchema 8 := {
    code := closedₛ packetFront_m (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have read x Y : φ.denote ρ x Y ↔ PacketFront_d pairs w A U K D S T B x Y :=
    readₛ packetFront_sat_l pairs Z.1 ((ρ.push x).push Y) (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨F,fn,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := L) (Y := P) (by
    intro x xl
    obtain_dep ⟨Y,front⟩ := all x xl
    exact ⟨Y,(pow Y).mpr front.2.1,(read x Y).mpr front⟩)
  exact ⟨P,F,fn,fun x Y xy => (read x Y).mp (law x Y xy)⟩

theoremₛ native_level_front
    (hw : M.IsOmega w) (space : Fseq_space_d pairs w D S)
    (free : ∀ Y, M.mem Y U → ¬ Finite_d pairs w Y)
    (tree : BudgetTree_d pairs w A U K D S T s)
    (hj : M.mem j w)
    (slen : ∃ i, M.mem i w ∧ M.IsSetFunctionFromTo pairs s i D ∧ M.MemberSubset i j)
    (splice : SpliceBudget_d Z w j)
    (nodeFront : ∀ y, M.mem y T → M.MemberSubset s y →
      M.IsSetFunctionFromTo pairs y j D → ∃ Q, PacketFront_d pairs w A U K D S T B y Q) :
    ∃ Q, PacketLevelFront_d pairs w A U K D S T B s j Q := by
  obtainₛ L,level := ⟪y ∈ T | s ⊆ y ∧ Formula.satisfies_isFunctionFromTo_iff(y,j,D)⟫ using pairs
  obtain_dep ⟨P,F,fn,good⟩ := native_level_choice Z (L := L) (T := T) (B := B) (by
    intro y yl
    obtain ⟨yt,sy,fy⟩ := (level y).mp yl
    exact nodeFront y yt sy fy)
  have good' y Y (yY : Entry_d M y Y F) :
      M.MemberSubset Y T ∧ BudgetTree_d pairs w A U K D S Y y :=
    ⟨(good y Y yY).2.1,(good y Y yY).1⟩
  obtain_dep ⟨Q,qb,sub,union,early,desc⟩ := native_level_graft Z hw space free tree hj slen level fn good' splice
  refine ⟨Q,qb,sub,early,?_⟩
  intro g bg
  obtain_dep ⟨y,Y,yY,yr,gy⟩ := native_level_branch Z hw space hj level fn good' union desc bg
  have front := good y Y yY
  obtain_dep ⟨n,hn,u,uy,ur,yu,V,vb,vt,vbt,before,vd⟩ := front.2.2 g gy
  have yS := ((level y).mp (fn.input_mem_of_pairMember yY)).2.1
  have fy := yr.isSetFunctionFromTo bg.1 ((hw.isOrdinal kp).transitive.memberSubset hj)
  have fu := ur.isSetFunctionFromTo bg.1 ((hw.isOrdinal kp).transitive.memberSubset hn)
  have jn := native_domain_subset Z fy fu yu
  have ge : ¬ M.mem n j := fun nj => KP.mem_irrefl_d kp n (jn n nj)
  refine ⟨n,hn,ge,u,(desc y Y yY u yu).mpr uy,ur,fun p hp => yu p (yS p hp),V,vb,vt,vbt,?_,?_⟩
  · intro x xq sx xu nx r old
    obtain_dep ⟨i,hi,fx⟩ := (space x).mp (qb.1.1 x xq)
    by_cases ij : M.mem i j
    · exact packet_rank_of_same_desc Z old
        (fun a z ext => (early x xq sx i ij fx a z ext).symm)
    have yx : M.MemberSubset y x := by
      rcases native_prefix_compare Z hw space (qb.1.1 x xq)
        (front.1.1.1 y front.1.2.1) (front.1.1.1 u uy) xu yu with xy | yx
      · have ij' := native_domain_subset Z fx fy xy
        rcases (hw.isOrdinal kp).wellOrder.linear.compare i hi j hj with eq | lt | gt
        · have e := Z.1.eq_of_same_members i j eq
          subst i
          exact fun t ht => (native_same_domain_subset Z fx fy xy).symm ▸ ht
        · exact (ij lt).elim
        exact (KP.mem_irrefl_d kp j (ij' j gt)).elim
      · exact yx
    have xy := (desc y Y yY x yx).mp xq
    exact packet_rank_of_desc_equal Z (fun v xv => (desc y Y yY v
      (fun p hp => xv p (yx p hp))).symm) (before x xy yx xu nx r old)
  intro x ux
  exact (desc y Y yY x (fun p hp => ux p (yu p hp))).trans (vd x ux)

#print axioms native_front_base
#print axioms native_level_choice
#print axioms native_level_front
end Formalizations.MeetingMADNegativeInner

