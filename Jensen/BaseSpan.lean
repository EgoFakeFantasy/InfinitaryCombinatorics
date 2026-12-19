import BaseSlice

/-! # Extension by visible names

The span of Y contains all values of names from Y. Closure under
normalization lets us replace any such name by its least one.
In particular, an old value in the span was already in Y. -/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Fine
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width

universe u
variable {M : Structure.{u}}
open InfinitaryCombinatorics.Jensen.Square
variable {ω U V B D W R s t r v X Y T j m n p q a b x y z w i k e f β d c u l α A C L N E F P Q o G H J K O S γ δ η ξ i' x' y' k' a' b' c' d' p' q' r' s' t' z' w' m' v' G' : M.Domain}
open YesMetaZFC.SetTheory.Internal

variable {Z : M.Models ZF} {D₀ : Nat}

set_predicate Span_d / span_m (U Y X) in M :=
  ⟪∀ w, w ∈ X ↔ ∃ i ∈ Y, ∃ x ∈ Y, ∃ y ∈ Y, Draw_d(U,i,x,y,w)⟫

theoremₛ span_ex (Z : M.Models ZF) (U Y : M.Domain) : ∃ X, Span_d U Y X := by
  obtainₛ P, pow := ⟪𝒫(U)⟫
  obtainₛ X, r := ⟪w ∈ P | ∃ i ∈ Y, ∃ x ∈ Y, ∃ y ∈ Y, Draw_d(U,i,x,y,w)⟫
  refine ⟨X,fun w => (r w).trans ⟨And.right,fun h => ⟨?_,h⟩⟩⟩
  obtain ⟨_,_,_,_,_,_,d⟩ := h
  exact (pow _).mpr d.sub

theoremₛ Span_d.unique (h : Span_d U Y X) (Z : M.Models ZF) (g : Span_d U Y T) :
    X = T := Z.1.eq_of_same_members _ _ fun x => (h x).trans (g x).symm

theoremₛ Span_d.sub (h : Span_d U Y X) (s : Next_d U V) (yu : M.MemberSubset Y U) :
    M.MemberSubset X V := by
  intro w wx
  obtain ⟨i,a,x,b,y,c,f⟩ := (h w).mp wx
  exact (s w).mpr ⟨i,x,y,yu _ a,yu _ b,yu _ c,f⟩

theoremₛ Span_d.mono (h : Span_d U Y X) (g : Span_d U T V) (s : M.MemberSubset Y T) :
    M.MemberSubset X V := by
  intro w wx
  obtain ⟨i,a,x,b,y,c,f⟩ := (h w).mp wx
  exact (g _).mpr ⟨i,s _ a,x,s _ b,y,s _ c,f⟩

theoremₛ Span_d.marker (h : Span_d U Y X) (Z : M.Models ZF) (hw : M.IsOmega ω)
    (wy : M.MemberSubset ω Y) : M.mem U X := by
  obtain ⟨i,t⟩ := num_exists_l (ZF.modelsKP Z) 1
  have a := wy _ (num_mem_l Z.1 hw t)
  exact (h _).mpr ⟨i,a,i,a,i,a,draw_level t⟩

theoremₛ Span_d.old (h : Span_d U Y X) (Z : M.Models ZF) (hw : M.IsOmega ω)
    (tr : M.TransitiveSet U) (wy : M.MemberSubset ω Y) (yu : M.MemberSubset Y U) :
    M.MemberSubset Y X := by
  obtain ⟨i,t⟩ := num_exists_l (ZF.modelsKP Z) 0
  have a := wy _ (num_mem_l Z.1 hw t)
  exact fun x xt => (h _).mpr ⟨i,a,x,xt,i,a,draw_old Z tr t (yu _ xt)⟩

theoremₛ Span_d.coords (h : Span_d U Y X) (a : Access Z U L Y 8)
    (wx : M.mem w X) (k : Low_d U L w i x y) : M.mem i Y ∧ M.mem x Y ∧ M.mem y Y := by
  obtain ⟨j,b,p,c,q,d,r⟩ := (h _).mp wx
  exact a.normal (by decide) b c d ⟨w,r,k⟩

theoremₛ Span_d.slice (h : Span_d U Y X) (hw : M.IsOmega ω)
    (l : Layer_d (pairs Z) ω γ U L) (wy : M.MemberSubset ω Y)
    (yu : M.MemberSubset Y U) (full : Prepared_d U L Y ω) : Slice_d X U Y := by
  have tr := l.tr hw
  have o := l.well hw
  have a := full.all Z hw tr o yu
  obtain ⟨i,t,iu⟩ := (l.stage hw).tag Z hw 0
  intro w
  refine ⟨fun g => ⟨h.old Z hw tr wy yu _ g,yu _ g⟩,fun g => ?_⟩
  exact (h.coords a g.1 (low_old Z tr o (l.sound hw).2.2.1 t iu g.2)).2.1

theoremₛ Floor_d.span (h : Floor_d (pairs Z) ω V X) (hw : M.IsOmega ω)
    (l : Layer_d (pairs Z) ω γ U L) (s : Next_d U V) (ux : M.mem U X)
    (xv : M.MemberSubset X V) (cut : Slice_d X U Y) : Span_d U Y X := by
  have v := l.under (s.mem Z hw (l.stage hw))
  have tr := l.tr hw
  intro w
  constructor
  · intro wx
    classical
    by_cases wu : M.mem w U
    · obtain ⟨i,t,iu⟩ := (l.stage hw).tag Z hw 0
      have iy := (cut _).mpr ⟨h.1 _ (num_mem_l Z.1 hw t),iu⟩
      exact ⟨i,iy,w,(cut _).mpr ⟨wx,wu⟩,i,iy,draw_old Z tr t wu⟩
    obtain ⟨i,x,y,g⟩ := low_ex Z (l.well hw) s (xv w wx)
    obtain ⟨_,a,b,c⟩ := h.decode hw wx ⟨v,wu,g⟩
    exact ⟨i,(cut _).mpr ⟨a,g.1.1⟩,x,(cut _).mpr ⟨b,g.1.2.1⟩,
      y,(cut _).mpr ⟨c,g.1.2.2.1⟩,g.1.2.2.2⟩
  rintro ⟨i,a,x,b,y,c,d⟩
  exact h.eval hw v ux (cut.left _ a) (cut.left _ b) (cut.left _ c)
    ⟨cut.right _ a,cut.right _ b,cut.right _ c,d⟩

theoremₛ Floor_d.no_marker (h : Floor_d (pairs Z) ω V X) (hw : M.IsOmega ω)
    (l : Layer_d (pairs Z) ω γ U L) (s : Next_d U V) (ux : ¬ M.mem U X)
    (xv : M.MemberSubset X V) : M.MemberSubset X U := by
  intro w wx
  apply Classical.byContradiction
  intro wu
  obtain ⟨_,_,_,g⟩ := low_ex Z (l.well hw) s (xv _ wx)
  exact ux (h.decode hw wx ⟨l.under (s.mem Z hw (l.stage hw)),wu,g⟩).1


end InfinitaryCombinatorics.Jensen.Fine
