import Formalizations.MeetingMADNegativeInner.PositiveGrid
import Formalizations.MeetingMADNegativeInner.PositiveCuts

/-!
# Positive pair-color thinning: internal eventual monochromatic rows

The model itself recursively chooses one positive side at each
natural-number row. Its positive pseudointersection then yields one
internal function of exact physical cutoffs.
-/
namespace Formalizations.MeetingMADNegativeInner
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport

universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

variable (M : Structure.{u}) in
set_predicate ColorRow_d / colorRow_m (R i Y) in M :=
  ⟪(∀ x ∈ Y, entry_sat_l(i,x,R)) ∨ (∀ x ∈ Y, ¬ entry_sat_l(i,x,R))⟫

variable (M : Structure.{u}) in
set_predicate ColorNext_d / colorNext_m (R i X Y) in M :=
  ⟪Y ⊆ X ∧ colorRow_sat_l(R,i,Y)⟫

variable (M : Structure.{u}) in
set_predicate ColorSub_d / colorSub_m (X Y) in M := ⟪Y ⊆ X⟫

variable (M : Structure.{u}) in
set_predicate ColorCut_d / colorCut_m (V R i t) in M :=
  ⟪(∀ x ∈ V, t ∈ x → entry_sat_l(i,x,R)) ∨
    (∀ x ∈ V, t ∈ x → ¬ entry_sat_l(i,x,R))⟫

variable {w A X R : M.Domain}

theoremₛ positive_color_cutoffs (hw : M.IsOmega w)
    (fam : MadFamily_d pairs w A) (pos : Positive_d pairs w A X) :
    ∃ V f, Positive_d pairs w A V ∧ M.MemberSubset V X ∧
      M.IsSetFunctionFromTo pairs f w w ∧ ∀ i t, Entry_d M i t f → ColorCut_d M V R i t := by
  obtainₛ P,power := ⟪𝒫(w)⟫
  obtainₛ D,mem := ⟪Y ∈ P | Positive_d(w,A,Y)⟫ using pairs
  have hx := (mem X).mpr ⟨(power X).mpr pos.1,pos⟩
  let η := (Definable.nilEnv R).push R
  let φ : UnarySchema (1+2) := { code := closedₛ colorNext_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have law i Y V : φ.denote ((η.push i).push Y) V ↔ ColorNext_d M R i Y V :=
    readₛ colorNext_sat_l M Z.1 (((η.push i).push Y).push V) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨F,fn,zero,next⟩ := ZFC.indexed_choice_l pairs Z φ η hw hx (by
    intro i Y _ hy
    have good := ((mem Y).mp hy).2
    obtainₛ V,plus := ⟪x ∈ Y | entry_sat_l(i,x,R)⟫
    obtainₛ W,minus := ⟪x ∈ Y | ¬ entry_sat_l(i,x,R)⟫
    have sv : M.MemberSubset V Y := fun x hx => ((plus x).mp hx).1
    have sw : M.MemberSubset W Y := fun x hx => ((minus x).mp hx).1
    have union x : M.mem x Y ↔ M.mem x V ∨ M.mem x W := by
      constructor
      · intro h
        exact (Classical.em (Entry_d M i x R)).elim (fun e => Or.inl ((plus x).mpr ⟨h,e⟩))
          (fun e => Or.inr ((minus x).mpr ⟨h,e⟩))
      · exact fun h => h.elim (sv x) (sw x)
    rcases positive_partition Z hw good sv sw union with hv | hv
    · exact ⟨V,(mem V).mpr ⟨(power V).mpr hv.1,hv⟩,
        (law i Y V).mpr ⟨sv,Or.inl (fun x hx => ((plus x).mp hx).2)⟩⟩
    exact ⟨W,(mem W).mpr ⟨(power W).mpr hv.1,hv⟩,
      (law i Y W).mpr ⟨sw,Or.inr (fun x hx => ((minus x).mp hx).2)⟩⟩)
  let ψ : BinarySchema 0 := { code := closedₛ colorSub_m (.bound 1) .newest }
  have rel Y V : ψ.denote (Definable.nilEnv D) Y V ↔ M.MemberSubset V Y :=
    readₛ colorSub_sat_l M (((Definable.nilEnv D).push Y).push V) (.bound 1) .newest
  have chain := ZF.rel_chain_l pairs zf ψ (Definable.nilEnv D) hw fn (by
    intro x y z _ _ _ xy yz
    exact (rel x z).mpr (fun m hm => (rel x y).mp xy m ((rel y z).mp yz m hm)))
    (fun i j x y ij ix jy => (rel x y).mpr ((law i x y).mp (next i j x y ij ix jy)).1)
  obtain_dep ⟨L,ran⟩ := ZF.exists_range_of_setFunction zf pairs fn.1 fn.2.1
  have count := small_range Z (hw.isOrdinal kp)
    (ZF.exists_inclusionInjection zf pairs (fun _ h => h)) fn.1 fn.2.1 ran
  have hpos Y (hy : M.mem Y L) : Positive_d pairs w A Y := by
    obtain_dep ⟨i,iy⟩ := (ran Y).mp hy
    exact ((mem Y).mp (fn.output_mem_of_pairMember iy)).2
  have hlinear Y (hy : M.mem Y L) W (hW : M.mem W L) :
      TailSub_d M w Y W ∨ TailSub_d M w W Y := by
    obtain_dep ⟨i,iy⟩ := (ran Y).mp hy
    obtain_dep ⟨j,jw⟩ := (ran W).mp hW
    have hi := fn.input_mem_of_pairMember iy
    have hj := fn.input_mem_of_pairMember jw
    obtain_dep ⟨o,_,ho⟩ := hw.1.1
    rcases (hw.isOrdinal kp).wellOrder.linear.compare i hi j hj with eq | ij | ji
    · have e := fn.1.2 i Y W iy ((Z.1.eq_of_same_members i j eq).symm ▸ jw)
      exact Or.inl ⟨o,ho,fun x hx _ => e ▸ hx⟩
    · exact Or.inr ⟨o,ho,fun x hx _ => (rel Y W).mp (chain i j Y W ij iy jw) x hx⟩
    exact Or.inl ⟨o,ho,fun x hx _ => (rel W Y).mp (chain j i W Y ji jw iy) x hx⟩
  obtain_dep ⟨B,bp,tail⟩ := positive_countable_tower Z hw fam count hpos hlinear
  obtainₛ V,inter := ⟪x ∈ B | x ∈ X⟫
  obtain_dep ⟨o,empty,ho⟩ := hw.1.1
  have ox := zero o empty
  have xtail := tail X ((ran X).mpr ⟨o,ox⟩)
  obtain_dep ⟨t,ht,fit⟩ := xtail
  have vp := positive_modfinite Z hw bp (Y := V)
    (fun x hx => bp.1 x ((inter x).mp hx).1)
    ⟨t,ht,fun x hx tx => (inter x).mpr ⟨hx,fit x hx tx⟩⟩
  let ρ := ((Definable.nilEnv V).push V).push R
  let θ : BinarySchema 2 := { code := closedₛ colorCut_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have clause i t : θ.denote ρ i t ↔ ColorCut_d M V R i t :=
    readₛ colorCut_sat_l M Z.1 ((ρ.push i).push t) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨f,ff,picked⟩ := ZFC.uniformize_formula_l pairs Z θ ρ (X := w) (Y := w) (by
    intro i hi
    obtain_dep ⟨j,succ,hj⟩ := hw.1.2 i hi
    obtain_dep ⟨Y,_,iy⟩ := fn.2.2 i hi
    obtain_dep ⟨W,_,jw⟩ := fn.2.2 j hj
    have h := ((law i Y W).mp (next i j Y W succ iy jw)).2
    obtain_dep ⟨t,ht,fit⟩ := tail W ((ran W).mpr ⟨j,jw⟩)
    exact ⟨t,ht,(clause i t).mpr (h.imp
      (fun h x xv tx => h x (fit x ((inter x).mp xv).1 tx))
      (fun h x xv tx => h x (fit x ((inter x).mp xv).1 tx)))⟩)
  exact ⟨V,f,vp,fun x hx => ((inter x).mp hx).2,ff,
    fun i t it => (clause i t).mp (picked i t it)⟩

#print axioms positive_color_cutoffs
end Formalizations.MeetingMADNegativeInner
