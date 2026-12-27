import Formalizations.MeetingMADNegativeInner.PositiveSupport
import CountableTower

/-! Internal countable modified chains and finite prefix cutoffs. -/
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
set_predicate RichClip_d / richClip_m (a Y X) in M :=
  ⟪∀ m, m ∈ X ↔ m ∈ Y ∧ m ∈ a⟫

variable {w L a : M.Domain}

/-- Internally clip every member of a countable chain by one fixed real.
There is a countable actual clipped family, not an external enumeration. -/
theoremₛ clipped_tower (hw : M.IsOmega w)
    (size : M.CardinalLessOrEqual pairs L w)
    (nonempty : ∃ Y, M.mem Y L)
    (sub : ∀ Y, M.mem Y L → M.MemberSubset Y w)
    (linear : ∀ Y, M.mem Y L → ∀ V, M.mem V L →
        TailSub_d M w Y V ∨ TailSub_d M w V Y)
    (meets : ∀ Y, M.mem Y L → MeetsInf_d M w Y a) :
    ∃ B, InfiniteReal_d M w B ∧ M.MemberSubset B a ∧
      ∀ Y, M.mem Y L → TailSub_d M w B Y := by
  obtainₛ P,power := ⟪𝒫(w)⟫
  let ρ := (Definable.nilEnv a).push a
  let φ : BinarySchema 1 := { code := closedₛ richClip_m (.bound 2) (.bound 1) .newest }
  have law Y X : φ.denote ρ Y X ↔ RichClip_d M a Y X :=
    readₛ richClip_sat_l M ((ρ.push Y).push X) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨f,fn,pick⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := L) (Y := P) (by
    intro Y hy
    obtain_dep ⟨X,cut⟩ := KP.intersection_exists_d kp Y a
    exact ⟨X,(power X).mpr (fun m hm => sub Y hy m ((cut m).mp hm).1),
      (law Y X).mpr cut⟩)
  obtain_dep ⟨K,ran⟩ := ZF.exists_range_of_setFunction zf pairs fn.1 fn.2.1
  have count := small_range Z (hw.isOrdinal kp) size fn.1 fn.2.1 ran
  have facts Y X (yx : Entry_d M Y X f) : M.mem Y L ∧ RichClip_d M a Y X :=
    ⟨fn.input_mem_of_pairMember yx,(law Y X).mp (pick Y X yx)⟩
  have big X (hx : M.mem X K) : InfiniteReal_d M w X := by
    obtain_dep ⟨Y,yx⟩ := (ran X).mp hx
    have h := facts Y X yx
    refine ⟨fun m hm => sub Y h.1 m ((h.2 m).mp hm).1,?_⟩
    intro i hi
    obtain_dep ⟨m,my,ma,im⟩ := meets Y h.1 i hi
    exact ⟨m,(h.2 m).mpr ⟨my,ma⟩,im⟩
  have chain X (hx : M.mem X K) X' (hx' : M.mem X' K) :
      TailSub_d M w X X' ∨ TailSub_d M w X' X := by
    obtain_dep ⟨Y,yx⟩ := (ran X).mp hx
    obtain_dep ⟨Y',yx'⟩ := (ran X').mp hx'
    have h := facts Y X yx
    have h' := facts Y' X' yx'
    rcases linear Y h.1 Y' h'.1 with e | e
    · obtain_dep ⟨t,ht,tail⟩ := e
      exact Or.inl ⟨t,ht,fun m hm tm => (h'.2 m).mpr
        ⟨tail m ((h.2 m).mp hm).1 tm,((h.2 m).mp hm).2⟩⟩
    obtain_dep ⟨t,ht,tail⟩ := e
    exact Or.inr ⟨t,ht,fun m hm tm => (h.2 m).mpr
      ⟨tail m ((h'.2 m).mp hm).1 tm,((h'.2 m).mp hm).2⟩⟩
  obtain_dep ⟨U,inf,tail⟩ := Mathias.countable_tower Z hw count big chain
  obtain_dep ⟨Y,hy⟩ := nonempty
  obtain_dep ⟨X,_,yx⟩ := fn.2.2 Y hy
  have hX := facts Y X yx
  obtain_dep ⟨t,ht,fit⟩ := tail X ((ran X).mpr ⟨Y,yx⟩)
  obtain_dep ⟨B,cut⟩ := KP.intersection_exists_d kp U a
  have sb : M.MemberSubset B w := fun m hm => inf.1 m ((cut m).mp hm).1
  have infB := tail_infinite Z hw inf sb ⟨t,ht,fun m hm tm =>
    (cut m).mpr ⟨hm,((hX.2 m).mp (fit m hm tm)).2⟩⟩
  refine ⟨B,infB,fun m hm => ((cut m).mp hm).2,?_⟩
  intro V hv
  obtain_dep ⟨X',_,vx⟩ := fn.2.2 V hv
  have hV := facts V X' vx
  obtain_dep ⟨t',ht',fit'⟩ := tail X' ((ran X').mpr ⟨V,vx⟩)
  exact ⟨t',ht',fun m hm tm => ((hV.2 m).mp (fit' m ((cut m).mp hm).1 tm)).1⟩

variable (M : Structure.{u}) in
set_predicate PrefixCut_d / prefixCut_m (L J B i t) in M :=
  ⟪∀ Y ∈ L, entry_sat_l(Y,i,J) → ∀ x ∈ B, t ∈ x → x ∈ Y⟫

/-- For a real which is almost included in every row of a countable
family, an internal finite prefix of those rows has one common
physical cutoff. -/
theoremₛ finite_prefix_cut (hw : M.IsOmega w) {J B n}
    (idx : M.IsSetInjectionFromTo pairs J L w)
    (tail : ∀ Y, M.mem Y L → TailSub_d M w B Y)
    (sb : M.MemberSubset B w) (hn : M.mem n w) :
    ∃ t, M.mem t w ∧ ∀ Y i, M.mem Y L → Entry_d M Y i J →
      (M.mem i n ∨ i=n) → ∀ m, M.mem m B → M.mem t m → M.mem m Y := by
  let ρ := (((Definable.nilEnv L).push L).push J).push B
  let φ : BinarySchema 3 := { code := closedₛ prefixCut_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have law i t : φ.denote ρ i t ↔ PrefixCut_d M L J B i t :=
    readₛ prefixCut_sat_l M Z.1 ((ρ.push i).push t) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨F,fn,choose⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := w) (Y := w) (by
    intro i hi
    by_cases h : ∃ Y, M.mem Y L ∧ Entry_d M Y i J
    · obtain_dep ⟨Y,hy,yi⟩ := h
      obtain_dep ⟨t,ht,fit⟩ := tail Y hy
      refine ⟨t,ht,(law i t).mpr (fun V hv vi m hm tm => ?_)⟩
      exact (idx.2 Y V i yi vi) ▸ fit m hm tm
    exact ⟨i,hi,(law i i).mpr (fun Y hy yi => (h ⟨Y,hy,yi⟩).elim)⟩)
  obtain_dep ⟨t,ht,bound⟩ := ZF.omega_prefix_bound_l zf hw fn hn
  refine ⟨t,ht,fun Y i hy yi below m hm tm => ?_⟩
  have iw := idx.1.output_mem_of_pairMember yi
  obtain_dep ⟨b,_,ib⟩ := fn.2.2 i iw
  exact (law i b).mp (choose i b ib) Y hy yi m hm
    (((hw.isOrdinal kp).mem (sb m hm)).transitive t tm b (bound i b below ib))

#print axioms clipped_tower
#print axioms finite_prefix_cut
end Formalizations.MeetingMADNegativeInner
