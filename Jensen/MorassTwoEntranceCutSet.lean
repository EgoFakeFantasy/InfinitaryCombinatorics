import MorassTwoCutCalendar

/-! # Realize any finite set as the exact gap set

Start with an inclusion, which has no gaps. A preliminary extension
leaves room for a nontrivial left factor even when the requested
set is empty. The model schedules the remaining steps itself.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.MorassTwo
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Jensen.Fine (Same_d)
open InfinitaryCombinatorics.Jensen.Morass

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

variable {D' U' V' L' R' E' F' A' B' C' T' W' : M.Domain}


set_predicate ExactCuts_d / morassTwoExactCuts_m (X t) in M :=
  ⟪∀ x, ArrowGap_d(t,x) ↔ x ∈ X⟫

set_predicate EntranceLabels_d / morassTwoEntranceLabels_m (D i X) in M :=
  ⟪∀ x ∈ X, Label_d(D,i,x)⟫

theoremₛ CutEffect_d.exact_gaps (e : CutEffect_d P j k u s t)
    (Z : M.Models ZF) (arr : Arrow_d w u s) (ow : M.IsOrdinal w)
    (fix : Fixed_d w s) (used : ∀ x, ChosenCut_d P j k x ↔ M.mem x X) :
    ExactCuts_d X t := by
  intro x
  rw [e.1 x,used]
  exact ⟨fun h => h.elim (fun g => (g.not_fixed Z arr ow fix).elim) id,Or.inr⟩

theoremₛ Tower_d.cut_set (src : Tower_d (pairs Z) κ D N U H j a) (base : Base Z ω κ)
    (ia : M.mem i a) (fin : Finite_d (pairs Z) ω X) (labels : EntranceLabels_d D i X) :
    ∃ E K T L k b t, Le_d j k ∧ Tower_d (pairs Z) κ E K T L k b ∧
      Keeps_d D U j E T ∧ Map_d E i b t ∧ ExactCuts_d X t := by
  have ctx := src.upper base.ord
  have an' := src.2.1.predecessor_mem
  have in' := ctx.low.down an' ia
  obtain ⟨_,_,ci⟩ := ctx.low.cell in'
  obtain ⟨_,_,ca⟩ := ctx.low.cell an'
  obtain ⟨s,leg,fix⟩ := ctx.low.fixed_map (Initial.inclusions ctx.low) an' ia ci
  have oj := ctx.ord.mem src.2.2.2.2.2.1.predecessor_mem
  obtain ⟨k,P,ok,jk,picks,used⟩ := cut_calendar Z oj base.hw fin
  have req : CutList_d D i j k P := by
    intro l d
    obtain ⟨_,_,suc,p⟩ := picks _ d
    exact ⟨_,_,suc,p,labels _ ((used _).mp ⟨_,d,p.1⟩)⟩
  obtain ⟨_,_,_,_,_,_,_,mid,kept,m,_,_,eff⟩ := src.run base leg ok jk req
  exact ⟨_,_,_,_,_,_,_,jk,mid,kept,m,(eff _ _ ca).exact_gaps Z
    (ctx.low.arrow an' ci ca leg) (ctx.low.row in' ci).1 fix used⟩

theoremₛ Tower_d.later_cut_set (src : Tower_d (pairs Z) κ D N U H j a) (base : Base Z ω κ)
    (ia : M.mem i a) (fin : Finite_d (pairs Z) ω X) (labels : EntranceLabels_d D i X) :
    ∃ E K T L k b t, M.mem j k ∧ Tower_d (pairs Z) κ E K T L k b ∧
      Keeps_d D U j E T ∧ Map_d E i b t ∧ ExactCuts_d X t := by
  have ctx := src.upper base.ord
  have an' := src.2.1.predecessor_mem
  obtain ⟨_,m⟩ := Initial.some_map ctx.low an' ia
  obtain ⟨_,_,_,_,_,_,step⟩ := src.step base m
  have kept := step.keeps src
  have cp : LowerCopy Z D _ N := ⟨ctx.low.ord,(kept.copies src).1⟩
  have mid := step.2.2.2
  have ab := step.1.1
  have ib := (base.ord.mem mid.1).transitive _ ab _ ia
  obtain ⟨_,_,_,_,_,_,_,hk,last,more,t,gaps⟩ := mid.cut_set base ib fin
    (fun _ x => cp.label (ctx.low.down an' ia) (labels _ x))
  have jh := src.2.2.2.2.2.1.predecessor_mem
  exact ⟨_,_,_,_,_,_,_,hk.below (last.at_index base.ord).ord jh,last,
    kept.compose more (mid.at_index base.ord) (.inr jh),t,gaps⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
