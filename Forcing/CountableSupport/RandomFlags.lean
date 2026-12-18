import RandomReadback
import LaverProper

/-! One table per column. A finite request can always be added to a position. -/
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
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate Flags_d / flags_m (w Q h) in M using I :=
  ⟪∃ l ∈ w, Formula.satisfies_isFunctionFromTo_iff(h,l,Q)⟫

set_predicate Adds_d / adds_m (w Q h U) in M using I :=
  ⟪U ⊆ Q → ∃ g, Flags_d(w,Q,g) ∧ h ⊆ g ∧
    ∀ H ∈ U, ∃ j ∈ w, entry_sat_l(j,H,g)⟫
end

theoremₛ push (hw : M.IsOmega w) (flags : Flags_d pairs w Q h) (hq : M.mem H Q) :
    ∃ g, Flags_d pairs w Q g ∧ M.MemberSubset h g ∧ ∃ j, M.mem j w ∧ ent j H g := by
  obtain_dep ⟨l,hl,fh⟩ := flags
  obtain_dep ⟨m,sm,hm⟩ := hw.1.2 l hl
  obtainₛ g,fg,read := ⟪j ∈ m ↦ Y ∈ Q | entry_sat_l(j,Y,h) ∨
    (j = l ∧ Y = H)⟫ using pairs
  case total =>
    intro j hj
    rcases (sm j).mp hj with jl | eq
    · obtain_dep ⟨Y,_,jy⟩ := fh.2.2 j jl
      exact ⟨Y,.inl jy⟩
    exact ⟨H,.inr ⟨Z.1.eq_of_same_members j l eq,rfl⟩⟩
  case unique =>
    intro j _ X Y a b
    rcases a with jx | ⟨rfl,rfl⟩
    · rcases b with jy | ⟨rfl,rfl⟩
      · exact fh.1.2 j X Y jx jy
      exact (KP.mem_irrefl_d kp _ (fh.input_mem_of_pairMember jx)).elim
    rcases b with jy | ⟨_,rfl⟩
    · exact (KP.mem_irrefl_d kp _ (fh.input_mem_of_pairMember jy)).elim
    rfl
  case bound =>
    rintro j Y _ (jy|⟨_,rfl⟩)
    · exact fh.output_mem_of_pairMember jy
    exact hq
  refine ⟨g,⟨m,hm,fg⟩,?_,l,hl,(read l H).mpr ⟨sm.predecessor_mem,.inr ⟨rfl,rfl⟩⟩⟩
  intro a ha
  obtain_dep ⟨j,Y,code⟩ := fh.1.1 a ha
  have jy : ent j Y h := ⟨a,code,ha⟩
  obtain_dep ⟨b,pair,hb⟩ := (read j Y).mpr ⟨(sm j).mpr (.inl (fh.input_mem_of_pairMember jy)),.inl jy⟩
  exact (kpair_unique_l M Z.1 code pair).symm ▸ hb

/-- Extend a finite list of commitments without changing any earlier
column. Finite batches may have nonstandard size. -/
theoremₛ extend (hw : M.IsOmega w) (flags : Flags_d pairs w Q h) (fu : fin U)
    (sub : M.MemberSubset U Q) :
    ∃ g, Flags_d pairs w Q g ∧ M.MemberSubset h g ∧
      ∀ H, M.mem H U → ∃ j, M.mem j w ∧ ent j H g := by
  let ρ := (((Definable.nilEnv w).push w).push Q).push h
  let φ : UnarySchema 3 := {
    code := closedₛ adds_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel X : φ.denote ρ X ↔ Adds_d pairs w Q h X :=
    readₛ adds_sat_l pairs Z.1 (ρ.push X) (.bound 3) (.bound 2) (.bound 1) .newest
  suffices a : φ.denote ρ U from (rel U).mp a sub
  refine ZF.finite_ind_l pairs zf hw φ ρ ?_ ?_ U fu
  · exact fun X e => (rel X).mpr fun _ => ⟨h,flags,fun _ a => a,fun y b => (e y b).elim⟩
  intro X H Y _ ih ins
  apply (rel Y).mpr
  intro yq
  obtain_dep ⟨g,fg,hg,haveX⟩ := (rel X).mp ih (fun a ha => yq a ((ins a).mpr (.inl ha)))
  obtain_dep ⟨f,ff,gf,last⟩ := push Z hw fg (yq H ((ins H).mpr (.inr rfl)))
  refine ⟨f,ff,Miller.go hg gf,?_⟩
  intro K hk
  rcases (ins K).mp hk with hx | rfl
  · obtain_dep ⟨j,hj,a,pair,ha⟩ := haveX K hx
    exact ⟨j,hj,a,pair,gf a ha⟩
  exact last

end RandomTree
end InfinitaryCombinatorics.CountableSupport
