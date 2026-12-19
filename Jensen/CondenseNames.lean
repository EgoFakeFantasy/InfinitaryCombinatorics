import Condensation

/-! # Extending an ordered collapse to the span of names

Substitution on names descends to their values in both directions.
To test equality in the reverse direction, the lower trace contains
a witness distinguishing any two unequal names. -/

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

set_predicate Sends_d / sends_m (U V j w v) in M :=
  ⟪∃ i x y k a b, rd_entry0_sat_l(i,k,j) ∧ rd_entry0_sat_l(x,a,j) ∧
    rd_entry0_sat_l(y,b,j) ∧ Draw_d(U,i,x,y,w) ∧ Draw_d(V,k,a,b,v)⟫

structure Extension (Z : M.Models ZF) (ω U L X V N j P Q Y : M.Domain) : Prop
    extends Chart Z ω U L X V N j where
  prepped : Prepared_d U L X ω
  source : Next_d U P
  target : Next_d V Q
  span : Span_d U X Y
  slice : Slice_d Y U X

namespace Extension
variable (h : Extension Z ω U L X V N j P Q Y)
include h

theoremₛ access : Access Z U L X 8 :=
  h.prepped.all Z h.hw h.tr h.well h.sub

theoremₛ trace (e : Sends_d U V j w w') : M.mem w Y ∧ M.mem w' Q := by
  obtain ⟨_,_,_,_,_,_,i,x,y,d,t⟩ := e
  exact ⟨(h.span _).mpr ⟨_,h.src i,_,h.src x,_,h.src y,d⟩,
    (h.target _).mpr ⟨_,_,_,h.tar i,h.tar x,h.tar y,t⟩⟩

theoremₛ sends (wy : M.mem w Y) : ∃ w', Sends_d U V j w w' := by
  obtain ⟨i,ix,x,xx,y,yx,r⟩ := (h.span _).mp wy
  obtain ⟨i',e⟩ := h.map ix
  obtain ⟨x',f⟩ := h.map xx
  obtain ⟨y',g⟩ := h.map yx
  obtain ⟨w',d⟩ := draw_ex Z V i' x' y'
  exact ⟨w',_,_,_,_,_,_,e,f,g,r,d⟩

theoremₛ onto (wq : M.mem w' Q) : ∃ w, Sends_d U V j w w' := by
  obtain ⟨i',x',y',iv,xv,yv,r⟩ := (h.target _).mp wq
  obtain ⟨i,e⟩ := h.back iv
  obtain ⟨x,f⟩ := h.back xv
  obtain ⟨y,g⟩ := h.back yv
  obtain ⟨w,d⟩ := draw_ex Z U i x y
  exact ⟨w,_,_,_,_,_,_,e,f,g,d,r⟩

theoremₛ same (e : Sends_d U V j w w') (f : Sends_d U V j v v') :
    w = v ↔ w' = v' := by
  obtain ⟨_,_,_,_,_,_,i,x,y,d,t⟩ := e
  obtain ⟨_,_,_,_,_,_,k,a,b,r,s⟩ := f
  exact h.draw_eq h.access (by decide) i x y k a b d r t s

theoremₛ old (e : Rd_entry_d x x' j) : Sends_d U V j x x' := by
  obtain ⟨i,t⟩ := num_exists_l (ZF.modelsKP Z) 0
  obtain ⟨i',f⟩ := h.map (h.nat _ (num_mem_l Z.1 h.hw t))
  exact ⟨i,x,i,i',x',i',f,e,f,draw_old Z h.tr t (h.sub _ (h.src e)),
    draw_old Z h.vt ((h.num f _).mp t) (h.tar e)⟩

theoremₛ left (e : Sends_d U V j w w') (wu : M.mem w U) : Rd_entry_d w w' j := by
  obtain ⟨v,f⟩ := h.map ((h.slice _).mpr ⟨(h.trace e).1,wu⟩)
  exact (h.same (h.old f) e).mp rfl ▸ f

theoremₛ right (e : Sends_d U V j w w') (wv : M.mem w' V) : Rd_entry_d w w' j := by
  obtain ⟨v,f⟩ := h.back wv
  exact (h.same (h.old f) e).mpr rfl ▸ f

theoremₛ earlier (e : Sends_d U V j w w') : M.mem w U ↔ M.mem w' V :=
  ⟨fun m => h.tar (h.left e m),fun m => h.sub _ (h.src (h.right e m))⟩

theoremₛ member (e : Sends_d U V j w w') (f : Sends_d U V j v v') :
    M.mem w v ↔ M.mem w' v' := by
  have a := h.trace f
  obtain ⟨_,_,_,_,_,_,i,x,y,d,t⟩ := f
  constructor
  · intro m
    exact (h.draw_mem h.access (by decide) i x y (h.left e (h.source.children (h.span.sub h.source h.sub _ a.1) _ m)) d t).mp m
  intro m
  exact (h.draw_mem h.access (by decide) i x y (h.right e (h.target.children a.2 _ m)) d t).mpr m

theoremₛ graph :
    ∃ F, Mc_iso_d Y Q F ∧ ∀ w w', Rd_entry_d w w' F ↔ Sends_d U V j w w' := by
  let I := pairs Z
  obtainₛ F, fn, g := ⟪w ∈ Y ↦ v ∈ Q | Sends_d(U,V,j,w,v)⟫ using I
  case total => exact fun _ m => h.sends m
  case unique => exact fun _ _ _ _ a b => (h.same a b).mp rfl
  case bound => exact fun _ _ _ a => (h.trace a).2
  have r w v : Rd_entry_d w v F ↔ Sends_d U V j w v :=
    (g w v).trans ⟨And.right,fun e => ⟨(h.trace e).1,e⟩⟩
  refine ⟨F,⟨⟨fn0_of_function_l (ZF.modelsKP Z) fn,?_,?_⟩,?_⟩,r⟩
  · intro v m
    obtain ⟨w,e⟩ := h.onto m
    exact ⟨w,(r w v).mpr e⟩
  · exact fun _ _ _ _ e f => h.member ((r _ _).mp e) ((r _ _).mp f)
  exact fun _ _ _ e f => (h.same ((r _ _).mp e) ((r _ _).mp f)).mpr rfl

end Extension

end InfinitaryCombinatorics.Jensen.Fine
