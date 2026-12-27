import MorassTwoTrackLabels

/-! # Covering all sufficiently late stages by two-move intervals

The cover is a condition on the old tower. Each time belongs to
a half-open interval between sites. No terminal row or good column
is assumed. The two intervals of motion may contain idle stages.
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

variable {Γ Λ Δ Ω χ ρ π Q' P' H' N' S' X' Y' : M.Domain}

set_predicate TwinWindows_d / morassTwoTwinWindows_m (D U H J P Q A B t) in M :=
  ⟪∀ l ∈ H, t ∈ l → ∃ i ∈ J, ∃ k ∈ J, Le_d(i,l) ∧ l ∈ k ∧
    ∃ x y z w σ τ f g b c, MarkSite_d(P,A,i,x,σ,f,b) ∧ MarkSite_d(Q,B,i,z,τ,g,c) ∧
      rd_entry0_sat_l(k,y,P) ∧ rd_entry0_sat_l(k,w,Q) ∧ TwinWindow_d(D,U,i,k,x,y,z,w,f,g)⟫

set_predicate TwinMarked_d / morassTwoTwinMarked_m (D N U H J P Q A B δ γ) in M :=
  ⟪TwinShift_d(U,H,N,J,P,Q) ∧ VerticalMarks_d(D,U,J,P,A,δ) ∧
    VerticalMarks_d(D,U,J,Q,B,γ) ∧ ∃ t ∈ H, TwinWindows_d(D,U,H,J,P,Q,A,B,t)⟫

theoremₛ TwinEnd_d.rect (h : TwinEnd_d V H N P Q K θ ξ p q)
    (a : LimitArrows_d V H J R K) (first : Arrow_d J N P) (second : Arrow_d J N Q)
    (ix : Rd_entry_d i x P) (iz : Rd_entry_d i z Q) : Rect_d V i x z H N ξ := by
  obtain ⟨_,r⟩ := a.1 _ (first.fn.bound_l ix).1
  obtain ⟨_,_,u,v,g⟩ := h.2.2.2.2.2.2.2 _ _ r
  obtain rfl := first.eq ix u
  obtain rfl := second.eq iz v
  exact ⟨_,(a.2.1 _ _ r).2,g.2.2.2.1,g.2.2.2.2.1⟩

theoremₛ TwinWindows_d.lower (win : TwinWindows_d D U H J P Q A B t)
    (line : Along Z D N U V H p) (marks : VerticalMarks_d D U J P A δ)
    (trace : Traces_d P p) (codes : VerticalCodes_d P A G) : TailJumps_d D U V H p N J G t w := by
  intro l e u tl _ rec₀
  obtain ⟨i,a,_,_,il,lk,_,_,_,_,_,_,_,_,_,_,s,_,ky,_,c⟩ :=
    win _ (line.site_idx (rec₀.site line)) tl
  obtain ⟨_,v,h⟩ := c.lower line (trace _ _ s.1) (trace _ _ ky) il lk rec₀
  obtain ⟨_,m⟩ := marks.code codes s v
  exact ⟨i,a,_,u,m,h⟩

theoremₛ TwinWindows_d.higher (win : TwinWindows_d D U H J P Q A B t)
    (ctx : LimitProjection Z D N U V H L θ) (arrows : LimitArrows_d V H J R K)
    (h : TwinEnd_d V H N P Q K θ ξ p q) (shift : TwinShift_d U H N J P Q)
    (marks : VerticalMarks_d D U J Q B γ) (codes : VerticalCodes_d Q B F) :
    TailJumps_d D U V H q ξ J F t N := by
  intro l e u tl ne rec₀
  obtain ⟨_,_,_,ap,aq,tr,sr,_⟩ := id h
  have line := ctx.along aq
  obtain ⟨i,a,_,_,il,lk,_,_,_,_,_,_,_,_,_,_,s,r,ky,kw,c⟩ :=
    win _ (line.site_idx (rec₀.site line)) tl
  obtain ⟨_,⟨_,_,cell,af⟩,_⟩ := marks.data r
  have rect := h.rect arrows shift.1.1 shift.2.1 s.1 r.1
  obtain ⟨_,v,d,b⟩ := c.higher ctx ap aq (tr _ _ s.1) (tr _ _ ky) (sr _ _ r.1)
    (sr _ _ kw) rect (fun _ _ m => ⟨_,_,cell,(af.fn.bound_l m).2⟩) il lk ne rec₀
  obtain ⟨_,m⟩ := marks.code codes r d
  exact ⟨i,a,_,v,m,b⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
