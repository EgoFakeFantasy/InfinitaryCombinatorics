import Formalizations.MeetingMADNegativeInner.NativeBudgetReplace
import Formalizations.MeetingMADNegativeInner.RichColor

/-! Finite simultaneous stops in the native pure weighted front.
The finite family of stop predicates is an actual model object. -/
namespace Formalizations.MeetingMADNegativeInner

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.SetTheory.Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M Z.1 (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP zf

variable (I : kpair_convention_l.Interpretation M) in
set_predicate PacketGoodAny_d / packetGoodAny_m (w A U K D S T F x) in M using I :=
  ⟪∃ B ∈ F, packetGood_sat_l(w,A,U,K,D,S,T,B,x)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate PacketStopRow_d / packetStopRow_m (w A U K D S T R x B Y) in M using I :=
  ⟪∀ a, a ∈ Y ↔ a ∈ R ∧ ∃ y ∈ T, fseq_end_sat_l(w,y,x,a) ∧
    packetGood_sat_l(w,A,U,K,D,S,T,B,y)⟫

variable {w A U K D S T F R x : M.Domain}

/-- Each actual stop has its literal subrow, and the finite set of
all those subrows covers the given good-any row. A single member
of the finite stop family therefore preserves the old richness. -/
theoremₛ native_good_any_rich_choice (hw : M.IsOmega w)
    (free : ∀ Y, M.mem Y U → ¬ Finite_d pairs w Y)
    (ram : RawHomFinite_d pairs w U)
    (finite : Finite_d pairs w F)
    {G k r : M.Domain} (rich : RichAt_d pairs w A U k r G)
    (good : ∀ a, M.mem a G → M.mem a R ∧
      ∃ y, M.mem y T ∧ Fseq_end_d pairs w y x a ∧
        PacketGoodAny_d pairs w A U K D S T F y) :
    ∃ B, M.mem B F ∧ ∃ J, PacketStopRow_d pairs w A U K D S T R x B J ∧
      RichAt_d pairs w A U k r J := by
  obtain_dep ⟨P,power⟩ := ZF.exists_powerSet zf R
  let ρ := (((((((((Definable.nilEnv w).push w).push A).push U).push K).push D).push S).push T).push R).push x
  let φ : BinarySchema 9 := {
    code := closedₛ packetStopRow_m (.bound 10) (.bound 9) (.bound 8) (.bound 7) (.bound 6)
      (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have read B Y : φ.denote ρ B Y ↔ PacketStopRow_d pairs w A U K D S T R x B Y :=
    readₛ packetStopRow_sat_l pairs Z.1 ((ρ.push B).push Y)
      (.bound 10) (.bound 9) (.bound 8) (.bound 7) (.bound 6)
      (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨E,fn,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := F) (Y := P) (by
    intro B hB
    obtainₛ Y,cut := ⟪a ∈ R | ∃ y ∈ T, fseq_end_sat_l(w,y,x,a) ∧
      packetGood_sat_l(w,A,U,K,D,S,T,B,y)⟫ using pairs
    exact ⟨Y,(power Y).mpr (fun a ha => ((cut a).mp ha).1),(read B Y).mpr cut⟩)
  obtain_dep ⟨H,range⟩ := ZF.exists_range_of_setFunction zf pairs fn.1 fn.2.1
  obtain_dep ⟨n,hn,sz⟩ := finite
  have finH : Finite_d pairs w H := ⟨n,hn,small_range Z ((hw.isOrdinal kp).mem hn) sz fn.1 fn.2.1 range⟩
  have cover a (ha : M.mem a G) : ∃ Y, M.mem Y H ∧ M.mem a Y := by
    obtain_dep ⟨ar,y,yt,ext,B,bf,gb⟩ := good a ha
    obtain_dep ⟨Y,hY,bY⟩ := fn.2.2 B bf
    have row := (read B Y).mp (law B Y bY)
    exact ⟨Y,(range Y).mpr ⟨B,bY⟩,(row a).mpr ⟨ar,y,yt,ext,gb⟩⟩
  obtain_dep ⟨J,hJ,richJ⟩ := richAt_finite_cover Z hw free ram finH rich cover
  obtain_dep ⟨B,bJ⟩ := (range J).mp hJ
  exact ⟨B,fn.input_mem_of_pairMember bJ,J,(read B J).mp (law B J bJ),richJ⟩

/-- If no stop in the finite family has a pure front at the trunk,
prune all nodes that are good for any stop. Every surviving row
has exactly the old minimum rank, and every surviving branch keeps
its old budget. -/
theoremₛ native_finite_front_prune
    (hw : M.IsOmega w) (space : Fseq_space_d pairs w D S)
    {s} (tree : BudgetTree_d pairs w A U K D S T s)
    (fnK : M.IsSetFunctionFromTo pairs K w w)
    (free : ∀ Y, M.mem Y U → ¬Finite_d pairs w Y)
    (ram : RawHomFinite_d pairs w U)
    (finite : Finite_d pairs w F)
    (bad : ¬PacketGoodAny_d pairs w A U K D S T F s) :
    ∃ Q, BudgetTree_d pairs w A U K D S Q s ∧ M.MemberSubset Q T ∧
      ∀ x, M.mem x Q → M.MemberSubset s x →
        ¬ PacketGoodAny_d pairs w A U K D S T F x := by
  obtainₛ H,hH := ⟪x ∈ T | packetGoodAny_sat_l(w,A,U,K,D,S,T,F,x)⟫ using pairs
  obtain_dep ⟨Q,qt,sub,sq,cut,edge⟩ :=
    native_prune_avoid Z hw space tree.1 tree.2.1 (G := H)
      (fun h => bad ((hH s).mp h).2)
  have stay x (xq : M.mem x Q) (sx : M.MemberSubset s x) :
      ¬ PacketGoodAny_d pairs w A U K D S T F x := by
    intro gx
    have xt := sub x xq
    exact ((cut x).mp xq).2.2 x xt sx (fun _ h => h) ((hH x).mpr ⟨xt,gx⟩)
  have rank x (xq : M.mem x Q) (sx : M.MemberSubset s x) :
      ∀ r, PacketRank_d pairs w A U K D T x r → PacketRank_d pairs w A U K D Q x r := by
    intro r old
    obtain_dep ⟨i,hi,fs,k,ik,R,rr,card,minR⟩ := old
    obtainₛ G,gG := ⟪a ∈ R | ∃ y ∈ T, fseq_end_sat_l(w,y,x,a) ∧ y ∈ H⟫ using pairs
    obtain_dep ⟨V,vR⟩ := packet_succ_row_exists Z w D Q x
    have subV : M.MemberSubset V R := by
      intro a av
      obtain_dep ⟨ad,y,yq,ext⟩ := (vR a).mp av
      exact (rr a).mpr ⟨ad,y,sub y yq,ext⟩
    have cover a (ar : M.mem a R) : M.mem a G ∨ M.mem a V := by
      obtain_dep ⟨ad,y,yt,ext⟩ := (rr a).mp ar
      by_cases yh : M.mem y H
      · exact Or.inl ((gG a).mpr ⟨ar,y,yt,ext,yh⟩)
      exact Or.inr ((vR a).mpr ⟨ad,y,(edge x xq sx a y ext yt).mpr yh,ext⟩)
    have richV : RichAt_d pairs w A U k r V := by
      rcases richAt_binary Z ram minR.1 cover with richG | richV
      · exfalso
        have good a (ag : M.mem a G) : M.mem a R ∧
            ∃ y, M.mem y T ∧ Fseq_end_d pairs w y x a ∧
              PacketGoodAny_d pairs w A U K D S T F y := by
          obtain_dep ⟨ar,y,yt,ext,yh⟩ := (gG a).mp ag
          exact ⟨ar,y,yt,ext,((hH y).mp yh).2⟩
        obtain_dep ⟨B,bF,J,stop,richJ⟩ :=
          native_good_any_rich_choice Z hw free ram finite richG good
        have subJ : M.MemberSubset J R := fun a aj => ((stop a).mp aj).1
        have minJ := minRich_subrow Z minR subJ richJ
        have cardJ : PacketRow_d pairs w k J := ⟨card.1,fun a aj => card.2 a (subJ a aj)⟩
        have subD : M.MemberSubset J D := fun a aj => ((rr a).mp (subJ a aj)).1
        have rw := (hw.isOrdinal kp).transitive k card.1 r richJ.2.1
        apply stay x xq sx
        refine ⟨B,bF,native_front_join Z hw space tree.1 (sub x xq) fnK hi fs ik cardJ
          (richAt_nonempty Z hw free richJ) minJ subD ⟨i,hi,fs,k,ik,R,rr,card,minR⟩
          (native_replace_budget Z hw hi rw) ?_⟩
        intro a aj
        obtain_dep ⟨_,y,yt,ext,gy⟩ := (stop a).mp aj
        obtain_dep ⟨L,front⟩ := gy
        exact ⟨L,y,ext,front⟩
      exact richV
    exact ⟨i,hi,fs,k,ik,V,vR,⟨card.1,fun a av => card.2 a (subV a av)⟩,
      minRich_subrow Z minR subV richV⟩
  refine ⟨Q,⟨qt,sq,?_,?_,?_⟩,sub,stay⟩
  · intro x xq
    exact ⟨(tree.2.2.1 x (sub x xq)).1,((cut x).mp xq).2.1⟩
  · intro x xq sx
    obtain_dep ⟨r,rx⟩ := tree.2.2.2.1 x (sub x xq) sx
    exact ⟨r,rank x xq sx r rx⟩
  exact packetBudget_mono_same_rank Z tree.2.2.2.2 sub (fun _ h => h) rank

/-- Finite-stop pure decision: a genuine internally finite union
of dense alternatives admits one fixed alternative with a pure
minimum-rank front at the ORIGINAL trunk. -/
theoremₛ native_finite_front_dense
    (hw : M.IsOmega w) (space : Fseq_space_d pairs w D S)
    {s} (tree : BudgetTree_d pairs w A U K D S T s)
    (fnK : M.IsSetFunctionFromTo pairs K w w)
    (free : ∀ Y, M.mem Y U → ¬ Finite_d pairs w Y)
    (ram : RawHomFinite_d pairs w U)
    (finite : Finite_d pairs w F)
    (dense : ∀ Q, BudgetTree_d pairs w A U K D S Q s → M.MemberSubset Q T →
      ∃ Y t B, M.mem B F ∧ M.mem Y B ∧ BudgetTree_d pairs w A U K D S Y t ∧
        M.MemberSubset Y Q ∧ M.MemberSubset s t) :
    ∃ B, M.mem B F ∧ PacketGood_d pairs w A U K D S T B s := by
  apply Classical.byContradiction
  intro bad
  obtain_dep ⟨Q,bt,sub,stay⟩ := native_finite_front_prune Z hw space tree fnK free ram finite bad
  obtain_dep ⟨Y,t,B,bF,yb,by',yq,st⟩ := dense Q bt sub
  exact stay t (yq t by'.2.1) st ⟨B,bF,Y,native_front_stop Z hw space by'
    (fun x hx => sub x (yq x hx)) yb⟩

end Formalizations.MeetingMADNegativeInner