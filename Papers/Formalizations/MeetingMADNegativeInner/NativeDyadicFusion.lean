import Formalizations.MeetingMADNegativeInner.NativeDyadicGeometric

namespace Formalizations.MeetingMADNegativeInner

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport

universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M Z.1 (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP zf

/- One actual fusion receipt: successive rank sequences agree below
a cutoff strictly beyond the stage, and the new sequence's tail there
has dyadic mass at most 2^(-succ stage). -/
variable (I : kpair_convention_l.Interpretation M) in
set_predicate FusionCut_d / fusionCut_m (w Seq j l) in M using I :=
  ⟪l ∈ w ∧ j ∈ l ∧ ∃ s g0 g1, Formula.satisfies_isSuccessor_iff(s,j) ∧
    entry_sat_l(j,g0,Seq) ∧ entry_sat_l(s,g1,Seq) ∧ dyadicTailSmall_sat_l(w,g1,s,l) ∧
    ∀ i ∈ l, ∀ r, entry_sat_l(i,r,g1) → entry_sat_l(i,r,g0)⟫

variable (M : Structure.{u}) in
set_predicate SuccessorStage_d / successorStage_m (Seq j g) in M :=
  ⟪∃ s, Formula.satisfies_isSuccessor_iff(s,j) ∧ entry_sat_l(s,g,Seq)⟫

variable (M : Structure.{u}) in
set_predicate RankAppears_d / rankAppears_m (w Seq i r t) in M :=
  ⟪t ∈ w ∧ ∃ g, entry_sat_l(t,g,Seq) ∧ entry_sat_l(i,r,g)⟫

/-- Genuine quantitative native fusion budgeting. The actual stage
sequence is internal, the cutoff witnesses are chosen by an internal
formula, and first appearance is an internal ordinal minimum. The
nonstandard finite-stage bookkeeping is never replaced by an external
sequence or an assumed budget on the final rank function. -/
theoremₛ dyadic_budget_fusion {w Seq Values base f o : M.Domain}
    (hw : M.IsOmega w) (zero : ∀ x, ¬ M.mem x o) (_ho : M.mem o w)
    (seqfn : M.IsSetFunctionFromTo pairs Seq w Values)
    (base_entry : Entry_d M o base Seq) (initial : DyadicBudget_d pairs w base)
    (fn : M.IsSetFunctionFromTo pairs f w w)
    (receipt : ∀ j, M.mem j w → ∃ l, FusionCut_d pairs w Seq j l)
    (stable : ∀ i r, M.mem i w → Entry_d M i r f →
      ∃ s g, M.SuccessorOf s i ∧ Entry_d M s g Seq ∧ Entry_d M i r g) :
    DyadicBudget_d pairs w f := by
  let ρ := ((Definable.nilEnv w).push w).push Seq
  let φ : BinarySchema 2 := {
    code := closedₛ fusionCut_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have read j l : φ.denote ρ j l ↔ FusionCut_d pairs w Seq j l :=
    readₛ fusionCut_sat_l pairs Z.1 ((ρ.push j).push l) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨Cut,cfn,claw⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := w) (Y := w) (by
    intro j hj
    obtain_dep ⟨l,hcut⟩ := receipt j hj
    exact ⟨l,hcut.1,(read j l).mpr hcut⟩)
  let η := (Definable.nilEnv Seq).push Seq
  let ψ : BinarySchema 1 := { code := closedₛ successorStage_m (.bound 2) (.bound 1) .newest }
  have read' j g : ψ.denote η j g ↔ SuccessorStage_d M Seq j g :=
    readₛ successorStage_sat_l M Z.1 ((η.push j).push g) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨F,ffn,flaw⟩ := ZFC.uniformize_formula_l pairs Z ψ η (X := w) (Y := Values) (by
    intro j hj
    obtain_dep ⟨s,hs,sw⟩ := hw.1.2 j hj
    obtain_dep ⟨g,gv,sg⟩ := seqfn.2.2 s sw
    exact ⟨g,gv,(read' j g).mpr ⟨s,hs,sg⟩⟩)
  have hsmall : ∀ j g l, M.mem j w → Entry_d M j g F → Entry_d M j l Cut →
      M.mem l w ∧ M.mem j l ∧ ∃ s, M.SuccessorOf s j ∧ DyadicTailSmall_d pairs w g s l := by
    intro j g l hj jg jl
    obtain_dep ⟨lw,jl',s,g0,g1,hs,jg0,sg1,tail,agree⟩ := (read j l).mp (claw j l jl)
    obtain_dep ⟨t,ht,tg⟩ := (read' j g).mp (flaw j g jg)
    have st := Structure.SuccessorOf.eq Z.1 ht hs
    subst t
    have ge := seqfn.1.2 s g g1 tg sg1
    subst g1
    exact ⟨lw,jl',s,hs,tail⟩
  have assign : ∀ i r, M.mem i w → Entry_d M i r f →
      Entry_d M i r base ∨ ∃ j g l, M.mem j w ∧ Entry_d M j g F ∧
        Entry_d M j l Cut ∧ Entry_d M i r g ∧ ¬ M.mem i l := by
    intro i r iw ir
    obtain_dep ⟨s,g,hs,sg,ig⟩ := stable i r iw ir
    obtain_dep ⟨s',hs',sw'⟩ := hw.1.2 i iw
    have sw : M.mem s w := Structure.SuccessorOf.eq Z.1 hs hs' ▸ sw'
    let θρ := ((((Definable.nilEnv w).push w).push Seq).push i).push r
    let θ : UnarySchema 4 := {
      code := closedₛ rankAppears_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
    have appear t : θ.denote θρ t ↔ RankAppears_d M w Seq i r t :=
      readₛ rankAppears_sat_l M Z.1 (θρ.push t) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
    obtain_dep ⟨t,_,ht,min⟩ := ZF.ordinal_min_l zf θ θρ ((hw.isOrdinal kp).mem sw)
      ((appear s).mpr ⟨sw,g,sg,ig⟩)
    obtain_dep ⟨tw,h,tg,ig'⟩ := (appear t).mp ht
    by_cases eq : t = o
    · subst t
      have ge := seqfn.1.2 o h base tg base_entry
      exact Or.inl (ge ▸ ig')
    · have nonempty : ∃ x, M.mem x t := Classical.byContradiction (fun none =>
        eq (Z.1.eq_of_same_members t o (fun x => ⟨fun h => (none ⟨x,h⟩).elim,
          fun h => (zero x h).elim⟩)))
      obtain_dep ⟨j,jw,st⟩ := hw.exists_predecessor_of_mem_of_nonempty zf tw nonempty
      obtain_dep ⟨g',_,jg'⟩ := ffn.2.2 j jw
      obtain_dep ⟨t',st',tg'⟩ := (read' j g').mp (flaw j g' jg')
      have tt := Structure.SuccessorOf.eq Z.1 st' st
      subst t'
      have ge := seqfn.1.2 t g' h tg' tg
      obtain_dep ⟨l,_,jl⟩ := cfn.2.2 j jw
      obtain_dep ⟨lw,jl',u,g0,g1,su,jg0,ug1,tail,agree⟩ := (read j l).mp (claw j l jl)
      have ut := Structure.SuccessorOf.eq Z.1 su st
      subst u
      have he := seqfn.1.2 t g1 h ug1 tg
      have notlower : ¬ M.mem i l := by
        intro il
        have hprev := agree i il r (he.symm ▸ ig')
        exact min j st.predecessor_mem ((appear j).mpr ⟨jw,g0,jg0,hprev⟩)
      exact Or.inr ⟨j,g',l,jw,jg',jl,ge.symm ▸ ig',notlower⟩
  exact dyadic_geometric_union Z hw initial fn ffn.1 cfn.1 hsmall assign

end Formalizations.MeetingMADNegativeInner

