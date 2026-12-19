import MorassSlideLine

/-! # Size and room at a last mark

For a fixed starting row evaluation is injective on slides, so regularity
bounds the total width. At a pause the old width becomes a new starting
point. Its slide lies above the entire image of any earlier arrow routed
through the old row.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Morass
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square InfinitaryCombinatorics.Jensen.Fine

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

set_predicate Starts_d / slideStarts_m (D q i p) in M :=
  ⟪∃ x, Slide_d(D,q,p,i,x)⟫

set_predicate Pauses_d / pauses_m (D h q) in M :=
  ⟪∀ l ∈ h, ∃ k ∈ h, l ∈ k ∧ ∃ j ∈ h, k ∈ j ∧ ∃ u B b,
    Cell_d(D,k,u,B) ∧ Pt_d(D,j,u) ∧ rd_entry0_sat_l(k,b,q) ∧ rd_entry0_sat_l(j,b,q)⟫

theoremₛ Slides_d.small (slides : Slides_d D h q P)
    (ctx : Limit Z D h) (hq : Path_d D h q) (st : Straighten_d D h)
    (base : Base Z ω κ) (hk : M.mem h κ) (width : NarrowLevels_d D h κ) :
    Few_d (pairs Z) κ P := by
  let ρ : Env M 2 := (⟨fun _ => D,fun _ => D⟩ : Env M 1) |>.push q
  let φ : BinarySchema 2 := {code := closedₛ slideStarts_m (.bound 3) (.bound 2) (.bound 1) .newest}
  have read i p : φ.denote ρ i p ↔ Starts_d D q i p :=
    readₛ slideStarts_sat_l Z.1 ..
  apply base.cover φ ρ (few_mem Z hk)
  · intro i ih X cut
    obtain ⟨u,B,c⟩ := ctx.cell ih
    have path {p} (px : M.mem p X) := slides.path ((cut _).mp px).1
    let I := pairs Z
    obtainₛ F, fn, entry := ⟪p ∈ X ↦ x ∈ u | Slide_d(D,q,p,i,x)⟫ using I
    case total =>
      intro p px
      exact (read _ _).mp ((cut p).mp px).2
    case unique =>
      intro p px x y a b
      exact (path px).eq a.1 b.1
    case bound =>
      intro p x px a
      exact ctx.point ih c ((path px).point a.1)
    refine ⟨u,width _ ih _ _ c,F,fn,?_⟩
    intro p r x e f
    obtain ⟨px,s⟩ := (entry _ _).mp e
    obtain ⟨rx,t⟩ := (entry _ _).mp f
    exact s.unique t ctx hq (path px) (path rx) st
  intro p mp
  obtain ⟨hp,i,x,s⟩ := (slides _).mp mp
  exact ⟨i,hp.idx s.1,(read _ _).mpr ⟨x,s⟩⟩

theoremₛ Pauses_d.above (pauses : Pauses_d D h q)
    (ctx : Limit Z D h) (hq : Path_d D h q) (st : Straighten_d D h)
    (inc : Inclusions_d D h) (hp : Path_d D h p) (s : Slide_d D q p l y)
    (ih : M.mem i h) :
    ∃ k j u B z, M.mem i k ∧ M.mem k h ∧ M.mem j h ∧ M.mem k j ∧
      Cell_d D k u B ∧ Pt_d D j u ∧ Rd_entry_d k z p ∧ Slide_d D q p j z := by
  obtain ⟨n,nh,in',ln⟩ := ctx.above ih (hp.idx s.1)
  obtain ⟨k,kh,nk,j,jh,kj,u,B,b,c,ju,kb,jb⟩ := pauses n nh
  have kn := (ctx.ord.mem kh).transitive
  obtain ⟨g,mg,fg⟩ := ctx.fixed_map inc jh kj c
  obtain ⟨_,_,d⟩ := ctx.cell jh
  have along : Along_d D q k j g :=
    ⟨mg,b,b,kb,jb,fg _ (ctx.point kh c (hq.point kb)),
      fg.straight (ctx.arrow jh c d mg) (ctx.row kh c).1 b⟩
  obtain ⟨z,kz⟩ := hp.get kh
  obtain ⟨w,jw⟩ := hp.get jh
  have later := s.later ctx.toStage hq hp st (kn _ nk _ ln) kz
  obtain rfl := ctx.value jh mg (fg _ (ctx.point kh c (hp.point kz))) (later.2 _ _ _ jw along)
  exact ⟨k,j,u,B,z,kn _ nk _ in',kh,jh,kj,c,ju,kz,later.later ctx.toStage hq hp st kj jw⟩

theoremₛ Slides_d.room (slides : Slides_d D h q P)
    (ctx : Limit Z D h) (hq : Path_d D h q) (st : Straighten_d D h)
    (inc : Inclusions_d D h) (pauses : Pauses_d D h q) :
    Room_d D h P := by
  intro p mp i x ix
  obtain ⟨hp,_,_,s⟩ := (slides _).mp mp
  obtain ⟨k,j,u,B,z,ik,kh,jh,kj,c,ju,kz,a⟩ :=
    pauses.above ctx hq st inc hp s (hp.idx ix)
  obtain ⟨r,hr,b⟩ := hq.slide ctx st jh ju
  obtain ⟨g,mg,xz⟩ := hp.edge ik ix kz
  have zu := ctx.point kh c (hp.point kz)
  refine ⟨j,jh,r,(slides _).mpr ⟨hr,j,u,b⟩,u,z,g,b.1,(a.ray b hq hp st zu).shadow,
    ctx.raise_map inc jh kj mg,xz,?_⟩
  intro t v e
  exact .inr (ctx.point kh c (ctx.bounds kh mg e).2)

end InfinitaryCombinatorics.Jensen.Morass
