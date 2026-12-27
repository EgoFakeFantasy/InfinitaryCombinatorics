import Formalizations.MeetingMADNegativeInner.NativeFusionCode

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

variable (I : kpair_convention_l.Interpretation M) in
set_predicate PacketRankValue_d / packetRankValue_m (w A U K D T s g o i r) in M using I :=
  ⟪∃ x ∈ T, Formula.satisfies_isRestriction_iff(x,g,i) ∧
    ((s ⊆ x ∧ packetRank_sat_l(w,A,U,K,D,T,x,r)) ∨
      (¬ s ⊆ x ∧ Formula.satisfies_extensionalEq_iff_eq(r,o)))⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate PacketRankSequence_d / packetRankSequence_m (w A U K D T s g o f) in M using I :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(f,w,w) ∧
    ∀ i r, entry_sat_l(i,r,f) → packetRankValue_sat_l(w,A,U,K,D,T,s,g,o,i,r)⟫

variable {w A U K D S T s g o f : M.Domain}

theoremₛ native_restriction_eq (hw : M.IsOmega w)
    {i x y} (hi : M.mem i w)
    (fn : M.IsSetFunctionFromTo pairs g w D)
    (xr : M.IsRestrictionOf pairs x g i) (yr : M.IsRestrictionOf pairs y g i) :
    x=y := by
  have iw := (hw.isOrdinal kp).transitive.memberSubset hi
  exact Z.1.eq_of_same_members x y (fun p => ⟨
    native_restriction_mono Z fn iw xr yr (fun _ h => h) p,
    native_restriction_mono Z fn iw yr xr (fun _ h => h) p⟩)

theoremₛ native_rank_sequence_exists
    (hw : M.IsOmega w) (bg : PacketBranch_d pairs w D T g)
    (ho : M.mem o w)
    (ranks : ∀ x, M.mem x T → M.MemberSubset s x →
      ∃ r, PacketRank_d pairs w A U K D T x r) :
    ∃ f, PacketRankSequence_d pairs w A U K D T s g o f := by
  let ρ := (((((((((Definable.nilEnv w).push w).push A).push U).push K).push D).push T).push s).push g).push o
  let φ : BinarySchema 9 := {
    code := closedₛ packetRankValue_m (.bound 10) (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have read i r : φ.denote ρ i r ↔ PacketRankValue_d pairs w A U K D T s g o i r :=
    readₛ packetRankValue_sat_l pairs Z.1 ((ρ.push i).push r) (.bound 10) (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨f,fn,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := w) (Y := w) (by
    intro i hi
    obtain_dep ⟨x,xt,xr⟩ := bg.2 i hi
    by_cases sx : M.MemberSubset s x
    · obtain_dep ⟨r,h⟩ := ranks x xt sx
      have rw : M.mem r w := by
        obtain_dep ⟨i',hi',fx,k,ik,R,rr,card,minR⟩ := h
        exact (hw.isOrdinal kp).transitive k card.1 r minR.1.2.1
      exact ⟨r,rw,(read i r).mpr ⟨x,xt,xr,Or.inl ⟨sx,h⟩⟩⟩
    exact ⟨o,ho,(read i o).mpr ⟨x,xt,xr,Or.inr ⟨sx,rfl⟩⟩⟩)
  exact ⟨f,fn,fun i r ir => (read i r).mp (law i r ir)⟩

theoremₛ native_rank_sequence_read
    (hw : M.IsOmega w) (bg : PacketBranch_d pairs w D T g)
    (rank : PacketRankSequence_d pairs w A U K D T s g o f)
    {i x r} (xr : M.IsRestrictionOf pairs x g i) (ir : Entry_d M i r f) :
    (M.MemberSubset s x ∧ PacketRank_d pairs w A U K D T x r) ∨
      (¬ M.MemberSubset s x ∧ r=o) := by
  obtain_dep ⟨y,_,yr,h⟩ := rank.2 i r ir
  have e := native_restriction_eq Z hw (rank.1.input_mem_of_pairMember ir) bg.1 xr yr
  subst y
  exact h

theoremₛ native_rank_sequence_budget
    (hw : M.IsOmega w) (fnK : M.IsSetFunctionFromTo pairs K w w)
    (bg : PacketBranch_d pairs w D T g)
    (empty : ∀ x, ¬ M.mem x o)
    (tree : BudgetTree_d pairs w A U K D S T s)
    (rs : PacketRankSequence_d pairs w A U K D T s g o f) :
    DyadicBudget_d pairs w f := by
  obtain_dep ⟨f₀,b₀,old⟩ := tree.2.2.2.2 g bg
  obtain_dep ⟨fn₀,K₀,hK,receipt⟩ := b₀
  refine ⟨rs.1,K₀,hK,?_⟩
  -- Extract the actual cardinal coefficient and reuse its denominator.
  intro n hn
  obtain_dep ⟨X,P,H,code,pow,prod,bound⟩ := receipt n hn
  obtain_dep ⟨X',code'⟩ := dyadic_mass_exists Z hw rs.1 hn
  have sub : M.MemberSubset X' X := by
    intro p pp
    obtain_dep ⟨i,hi,r,a,B,q,ir,ar,bn,bl,aq,iq⟩ := (code' p).mp pp
    obtain_dep ⟨x,xt,xr⟩ := bg.2 i ((hw.isOrdinal kp).transitive n hn i hi)
    rcases native_rank_sequence_read Z hw bg rs xr ir with yes | no
    · obtain_dep ⟨r₀,_,ir₀⟩ := fn₀.2.2 i (rs.1.input_mem_of_pairMember ir)
      have h := old i (rs.1.input_mem_of_pairMember ir) x xt xr yes.1 r₀ ir₀
      have e := packet_rank_unique Z hw fnK yes.2 h
      subst r₀
      exact (code p).mpr ⟨i,hi,r,a,B,q,ir₀,ar,bn,bl,aq,iq⟩
    exact (empty a (no.2 ▸ ar)).elim
  exact ⟨X',P,H,code',pow,prod,CantorMass.trans Z (CantorMass.inc Z sub) bound⟩

#print axioms native_restriction_eq
#print axioms native_rank_sequence_exists
#print axioms native_rank_sequence_read
#print axioms native_rank_sequence_budget
end Formalizations.MeetingMADNegativeInner


