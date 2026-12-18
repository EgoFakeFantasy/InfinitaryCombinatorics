import StemPair
import MadUpper

/-! One real agreeing cofinally often with every old Baire function.
The infinitely many colors use the row construction for MAD families. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Stem
open Localization
variable {ω A T b i s F H n p q t m : M.Domain} {U : M.Domain → Prop} {C R : BinarySchema 1}

/-- A single internal map with an infinite fiber over every number. -/
def Colors (I : kpair_convention_l.Interpretation M) (ω h : M.Domain) : Prop :=
  M.IsSetFunctionFromTo I h ω ω ∧
    ∀ x, M.mem x ω → ∃ Y, InfiniteReal_d M ω Y ∧ ∀ a, M.mem a Y → Entry_d M a x h

variable (M : Structure.{u}) in
set_predicate Decode_d / decode_m (J a x) in M :=
  ⟪∀ y, Mad.rowMember_sat_l(J,y,a) → Formula.satisfies_extensionalEq_iff_eq(x,y)⟫

theoremₛ colors (hw : M.IsOmega ω) : ∃ h, Colors pairs ω h := by
  obtain_dep ⟨J,sch⟩ := Miller.schedule Z hw
  let ρ := (Definable.nilEnv ω).push J
  let φ : BinarySchema 1 := { code := closedₛ decode_m (.bound 2) (.bound 1) .newest }
  have rel a x : φ.denote ρ a x ↔ Decode_d M J a x :=
    readₛ decode_sat_l M Z.1 ((ρ.push a).push x) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨h,fn,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := ω) (Y := ω) (by
    intro a _
    by_cases yes : ∃ x, Mad.RowMember_d M J x a
    · obtain_dep ⟨x,i,xi⟩ := yes
      obtain ⟨hx,_,key⟩ := sch.2 x i a xi
      refine ⟨x,hx,(rel a x).mpr ?_⟩
      rintro y ⟨j,yj⟩
      exact (key y j yj).1
    obtain_dep ⟨o,_,ho⟩ := hw.1.1
    exact ⟨o,ho,(rel a o).mpr (fun y h => (yes ⟨y,h⟩).elim)⟩)
  refine ⟨h,fn,fun x hx => ?_⟩
  obtain_dep ⟨Y,inf,row⟩ := Mad.infinite_row Z hw sch hx
  refine ⟨Y,inf,fun a ha => ?_⟩
  obtain_dep ⟨y,ay⟩ := (fn.2.1 a).mp (inf.1 a ha)
  exact ((rel a y).mp (law a y ay) x ((row a).mp ha).2) ▸ ay

variable (M : Structure.{u}) in
set_predicate MatchDigit_d / matchDigit_m (ω h f m q) in M :=
  ⟪∃ t F i a x, kpair_sat_l(q,t,F) ∧ i ∈ ω ∧ m ∈ i ∧
    entry_sat_l(i,a,t) ∧ entry_sat_l(i,x,f) ∧ entry_sat_l(a,x,h)⟫

theoremₛ match_digit (hw : M.IsOmega ω) (pos : Order_d C R pairs ω A T b)
    (side : HighSide pairs C R ω) (gen : Generic_d M A T A U)
    {h f} (col : Colors pairs ω h) (ff : M.IsSetFunctionFromTo pairs f ω ω)
    (hm : M.mem m ω) :
    ∃ i a x, M.mem i ω ∧ M.mem m i ∧ Cell M U i a ∧ Entry_d M i x f ∧ Entry_d M a x h := by
  let ρ := ((((Definable.nilEnv ω).push ω).push h).push f).push m
  let φ : UnarySchema 4 := { code := closedₛ matchDigit_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel q : φ.denote ρ q ↔ MatchDigit_d M ω h f m q :=
    readₛ matchDigit_sat_l M Z.1 (ρ.push q) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  let target := fun i a => ∃ x, Entry_d M i x f ∧ Entry_d M a x h
  have rows i (hi : M.mem i ω) : ∃ Y, InfiniteReal_d M ω Y ∧ ∀ a, M.mem a Y → target i a := by
    obtain_dep ⟨x,hx,ix⟩ := ff.2.2 i hi
    obtain_dep ⟨Y,inf,row⟩ := col.2 x hx
    exact ⟨Y,inf,fun a ha => ⟨x,ix,row a ha⟩⟩
  obtain_dep ⟨q,hq,hits⟩ := Mathias.meet Z gen φ ρ (by
    intro p hp
    obtain_dep ⟨q,hq,le,t,F,i,a,_,qt,hi,mi,ia,⟨x,ix,ax⟩,_⟩ :=
      target_extension Z hw pos side target (infinite_omega hw) rows ff hm hp
    exact ⟨q,hq,le,(rel q).mpr ⟨t,F,i,a,x,qt,hi,mi,ia,ix,ax⟩⟩)
  obtain_dep ⟨t,F,i,a,x,qt,hi,mi,ia,ix,ax⟩ := (rel q).mp hits
  exact ⟨i,a,x,hi,mi,⟨q,t,F,hq,qt,ia⟩,ix,ax⟩

variable (M : Structure.{u}) in
set_predicate Matches_d / matches_m (ω g f) in M :=
  ⟪∀ m ∈ ω, ∃ i ∈ ω, m ∈ i ∧ ∃ x ∈ ω, entry_sat_l(i,x,g) ∧ entry_sat_l(i,x,f)⟫

/-- Postcompose the generic by the ground coloring. This real can be
used against a whole old family, even when the original real is
eventually different from every old function. -/
theoremₛ adds_matches {N : Structure.{u}} (nz : N.Models ZFC) (hw : M.IsOmega ω)
    (pos : Order_d C R pairs ω A T b) (side : HighSide pairs C R ω)
    (j : M.Domain → N.Domain) (inj : Function.Injective j)
    (full : ∀ a y, N.mem y (j a) ↔ ∃ c, M.mem c a ∧ j c = y)
    {H} (sub : N.MemberSubset H (j A))
    (gen : Generic_d M A T A (fun p => N.mem (j p) H)) :
    ∃ g, N.IsSetFunctionFromTo (pairing nz) g (j ω) (j ω) ∧
      ∀ f, M.IsSetFunctionFromTo pairs f ω ω → Matches_d N (j ω) g (j f) := by
  obtain_dep ⟨d,fn,read⟩ := slot_graph Z nz pos j inj full sub gen
    (fun _ _ _ hp ps => sequence_in Z pos side gen hp ps) (fun _ => high_total Z hw pos side gen)
  obtain_dep ⟨h,col⟩ := colors Z hw
  obtain_dep ⟨g,fg,comp⟩ := ZF.exists_compositionFunction (ZFC.models_zf_l nz) (pairing nz) fn
    (image_function_l j inj full col.1)
  have mem {a b} : N.mem (j a) (j b) ↔ M.mem a b := image_member_l j inj full
  refine ⟨g,fg,fun f ff u hu => ?_⟩
  obtain ⟨m,hm,rfl⟩ := (full ω u).mp hu
  obtain_dep ⟨i,a,x,hi,mi,ia,ix,ax⟩ := match_digit Z hw pos side gen col ff hm
  have push {i x f} := (image_entry_iff_l j inj full (KP.exists_pair kp) nz.1 i x f).mp
  have edge := (read (j i) (j a)).mpr ⟨mem.mpr hi,slot_image Z nz j inj full ia⟩
  exact ⟨j i,mem.mpr hi,mem.mpr mi,j x,mem.mpr (ff.output_mem_of_pairMember ix),
    (comp _ _).mpr ⟨mem.mpr hi,j a,edge,push ax⟩,push ix⟩

end Stem

end InfinitaryCombinatorics.CountableSupport
