import MorassTwoLastPivot

/-! # Distinguishing the support of the first move

At the critical coordinate a jump record comes from the chosen horizontal
arrow. On a larger coordinate the same split can act nontrivially, but
its support is exactly the lower terminal image.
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

theoremₛ LastPivot_d.critical (s : LastPivot_d D U i j x y d)
    (line : Along Z D N U V H p) (ix : Rd_entry_d i x p) (jy : Rd_entry_d j y p)
    (it : Le_d i t) (tj : M.mem t j) (rec₀ : GapRecord_d D U V H p ξ t e u) :
    ArrowGap_d d u ∧ Coalesces_d D U p i u t u := by
  obtain ⟨k,m,ik,h⟩ := s
  obtain ⟨_,_,_,_,_,rt⟩ := h.2.2.2.2
  have kx := h.previous line jy rt.1 rt.2.2.1.1
  obtain rfl := rec₀.at_last line ix kx h.1 it tj
  have g := (h.record line kx jy (.inl rfl) rt.2.2.1.1 rec₀).2 rfl
  obtain ⟨_,m₀,_⟩ := id g
  exact ⟨g,line.stable ix kx it (line.low.bounds (line.inside jy) h.2.2.1 m₀).1⟩

theoremₛ LastPivot_d.support (s : LastPivot_d D U i j x y d)
    (ctx : LimitProjection Z D N U V H L θ)
    (ap : Ancestors_d V H N p) (aq : Ancestors_d V H ξ q)
    (ix : Rd_entry_d i x p) (jy : Rd_entry_d j y p)
    (iz : Rd_entry_d i z q) (jr : Rd_entry_d j r q) (xz : M.mem x z)
    (rect : Rect_d V i x z H N ξ)
    (step : SingleWitness_d D U i j x y n d) (zr : Level_d n z r)
    (it : Le_d i t) (tj : M.mem t j) (rec₀ : GapRecord_d D U V H q ξ t e u) :
    e = N := by
  obtain ⟨k,m,ik,h⟩ := s
  have left := ctx.along ap
  have right := ctx.along aq
  have jh := right.path.idx jr
  have up : UpperDiagram Z D N U H := ⟨ctx.low,ctx.ord,ctx.up,ctx.bound⟩
  obtain ⟨_,_,ci,za⟩ := right.coordinate iz
  obtain ⟨_,_,_,ck,_,rt⟩ := h.2.2.2.2
  have kh := ctx.ord.transitive _ jh _ h.2.1.1
  have zy := (ctx.up.ord kh ck).transitive _ (up.grow kh ik ci ck) _ za
  have a := h.restrict up jh ik step ⟨_,_,ci,za⟩ zr
  have kx := h.previous left jy rt.1 rt.2.2.1.1
  have kz := h.previous right jr zy a
  obtain rfl := rec₀.at_last right iz kz h.1 it tj
  obtain ⟨_,l,xe,zξ⟩ := (h.record right kz jr (.inr xz) a rec₀).1
  obtain ⟨_,_,_,_,b,c,v⟩ := ctx.top.rect_chain ctx.hl ik kh rect
  obtain rfl := ctx.top.uniq ctx.hl ⟨_,b,c⟩ (ap.2 _ _ kx)
  obtain rfl := ctx.top.uniq ctx.hl ⟨_,b,v⟩ (aq.2 _ _ kz)
  exact ctx.top.value ctx.hl b ((ctx.top.agree ctx.hl l b zξ v).2 _ xz _ xe) c

end InfinitaryCombinatorics.Jensen.MorassTwo
