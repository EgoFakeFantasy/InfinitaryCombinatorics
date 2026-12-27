import MorassTwoCapped

/-! # The three actions give a morass embedding

For a movable endpoint, naturality is a calculation at two kinds of
points. Evaluate composites at the only nonfixed point to recover
horizontal compatibility.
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

namespace Capped
variable (lift₀ : Capped Z D H a b f t m)
include lift₀

theoremₛ functions : Functions_d D a b m := by
  refine ⟨?_,?_,?_⟩
  · intro i ia
    obtain ⟨_,p⟩ := lift₀.full.get ia
    exact ⟨_,lift₀.full.bound p,(lift₀.level ia).mpr p,fun _ q =>
      lift₀.full.value Z ((lift₀.level ia).mp q) p⟩
  · intro i j x ia e l
    have r := (lift₀.level ia).mp e
    have xi := (lift₀.rows.label (ia.inside lift₀.rows.ord lift₀.src)).mp l
    obtain ⟨_,p⟩ := lift₀.cap.get (xi.trans ia lift₀.oa)
    have jh := (lift₀.full.bound r).inside lift₀.rows.ord lift₀.dst
    exact ⟨_,(lift₀.rows.label jh).mpr (lift₀.cap.under Z lift₀.oa p r xi),
      (lift₀.point ia l).mpr p,fun _ q => lift₀.cap.value Z ((lift₀.point ia l).mp q) p⟩
  intro i j u v e ja p q l
  obtain ⟨ij,z,_,zj,d⟩ := (lift₀.rows.arrow (ja.inside lift₀.rows.ord lift₀.src)).mp l
  have ia := ja.below lift₀.oa ij
  have iu := (lift₀.below ia).mp p
  have jv := (lift₀.level ja).mp q
  obtain ⟨_,r⟩ := lift₀.cap.get (zj.trans ja lift₀.oa)
  obtain ⟨_,h⟩ := tip Z lift₀.rows.ord
    (lift₀.rows.ord.transitive _ lift₀.dst _ (lift₀.cap.1.fn.bound_l iu).2)
    ((lift₀.cap.bound r).inside lift₀.rows.ord lift₀.dst)
  have law (w) := lift₀.read (q := w) ja l d iu r
  exact ⟨_,lift₀.cap.send lift₀.rows lift₀.src lift₀.dst ja l (.inl iu) jv
    ⟨_,_,_,d,iu,r,h⟩,(law _).mpr h,fun _ w => ((law _).mp w).unique Z h⟩

theoremₛ order : Order_d D a b m := by
  refine ⟨lift₀.last,?_,?_,?_⟩
  · intro i j u v ij ja p q
    exact lift₀.full.strict Z lift₀.oa (.inl ((lift₀.below (ja.below lift₀.oa ij)).mp p))
      ((lift₀.level ja).mp q) ij
  · intro i x y u v ia lx ly xy p q
    exact lift₀.cap.strict Z lift₀.oa ((lift₀.point ia lx).mp p) ((lift₀.point ia ly).mp q) xy
  intro i j x y ia cx p q
  have xi := (lift₀.rows.critical lift₀.src ia).mp cx
  subst x
  have ij := (lift₀.below ia).mp p
  have l := (lift₀.rows.label (lift₀.rows.ord.transitive _ lift₀.src _ ia)).mpr
    (show Le_d i i from .inl rfl)
  exact (lift₀.rows.critical lift₀.dst (lift₀.cap.1.fn.bound_l ij).2).mpr
    (lift₀.cap.1.eq ((lift₀.point_below ia l).mp q) ij)

theoremₛ commute (s : CapImage_d a f t i e q) (r : Rd_entry_d x y e)
    (p : CapValue_d a f t x u) (d : CapValue_d a f t y v) : Rd_entry_d u v q := by
  obtain ⟨_,_,_,h,k,b₀,g⟩ := s
  rcases (h.2 _ _).mp r with ⟨xi,rfl⟩|⟨rfl,rfl⟩
  · obtain rfl := lift₀.cap.value Z p d
    exact g.fix _ (lift₀.cap.strict Z lift₀.oa p (.inl k) xi)
  obtain rfl := lift₀.cap.value Z p (.inl k)
  obtain rfl := lift₀.cap.value Z d b₀
  exact g.hit

theoremₛ natural : Natural_d D a m := by
  intro i j e x y q u v ja l r h p d
  obtain ⟨lx,ly⟩ := lift₀.rows.stage.bounds (ja.inside lift₀.rows.ord lift₀.src) l r
  exact lift₀.commute ((lift₀.image ja l).mp h) r
    ((lift₀.point (.inr (ja.below lift₀.oa l.1)) lx).mp p) ((lift₀.point ja ly).mp d)

theoremₛ horizontal : Horizontal_d D a m := by
  intro i j k p q r u v w ka lp lq lr prod ep eq er
  have kh := ka.inside lift₀.rows.ord lift₀.src
  have ja := ka.below lift₀.oa lq.1
  obtain ⟨x,i',x',d,ii',xx',d'⟩ := (lift₀.image (.inr ja) lp).mp ep
  have h := (lift₀.image ka lq).mp eq
  obtain ⟨_,j',_,_,jj',_,g'⟩ := h
  have lx := (lift₀.rows.stage.bounds
    (lift₀.rows.ord.transitive _ lift₀.src _ ja) lp d.hit).2
  obtain ⟨y,e⟩ := lift₀.rows.stage.get kh lq lx
  obtain ⟨_,_,_,_,s⟩ := (lift₀.rows.arrow kh).mp lr
  have same := s.value Z (prod _ _ _ d.hit e) s.hit
  rw [← same] at s
  have ya := ((lift₀.rows.label kh).mp (lift₀.rows.stage.bounds kh lq e).2).trans ka lift₀.oa
  obtain ⟨_,yy'⟩ := lift₀.cap.get ya
  have s' := (lift₀.read ka lr s ii' yy').mp er
  exact d'.compose Z (lift₀.ob.mem (lift₀.cap.1.fn.bound_l jj').2)
    ((lift₀.cap.1.strict ii' jj').mp lp.1) g' s' (lift₀.commute ((lift₀.image ka lq).mp eq) e xx' yy')

theoremₛ embedding : Embedding_d D a b m :=
  ⟨lift₀.functions,lift₀.order,lift₀.horizontal,lift₀.natural⟩

end Capped

end InfinitaryCombinatorics.Jensen.MorassTwo
