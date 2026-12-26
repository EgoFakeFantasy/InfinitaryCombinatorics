import MorassTwoUpperFamilies

/-! # Arrows across the new upper successor

Each earlier family consists of the selected products through the
old last stage. Changing parentheses in the three components proves
both triangle laws through every other intermediate stage.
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

/-- The reverse change of parentheses to `Vertical_d.assoc`. The
last two maps and their composite are read at the actual intermediate
coordinates, including incoming lower arrows. -/
theoremₛ Vertical_d.right_assoc (fg : Vertical_d D x f g p)
    (ph : Vertical_d D x p h r) (gh : Vertical_d D y g h q)
    (ef : Embedding_d D x y f) (eg : Embedding_d D y a g)
    (eh : Embedding_d D a b h) (eq : Embedding_d D y b q)
    (ox : M.IsOrdinal x) (oy : M.IsOrdinal y) : Vertical_d D x f q r := by
  refine ⟨?_,?_,?_⟩
  · intro i j k ix ij jk
    obtain ⟨l,_,jl,lk⟩ := gh.level eg eh eq (ef.le ix ij) jk
    exact ph.1 _ _ _ ix (fg.1 _ _ _ ix ij jl) lk
  · intro i j s t u ix lab ij st tu
    have jy := ef.le ix ij
    obtain ⟨k,ka,jk,_⟩ := eg.fn.level jy
    obtain ⟨v,_,tv,vu⟩ := gh.point eg eh eq jy ka jk (ef.label ix ij lab st) tu
    exact ph.2.1 _ _ _ _ _ ix lab (fg.1 _ _ _ ix ij jk)
      (fg.2.1 _ _ _ _ _ ix lab ij st tv) vu
  intro i j u v e s t jx leg iu jv es st
  have ix : Le_d i x := .inr (jx.below ox leg.1)
  have uy := ef.le ix iu
  have vy := ef.le jx jv
  obtain ⟨k,ka,uk,_⟩ := eg.fn.level uy
  obtain ⟨l,la,vl,_⟩ := eg.fn.level vy
  obtain ⟨w,_,sw,wt⟩ := gh.image eg eh eq vy ka la uk vl (ef.leg jx iu jv leg es) st oy
  exact ph.2.2 _ _ _ _ _ _ _ jx leg (fg.1 _ _ _ ix iu uk) (fg.1 _ _ _ jx jv vl)
    (fg.2.2 _ _ _ _ _ _ _ jx leg iu jv es sw) wt

set_predicate Arrival_d / morassTwoArrival_m (D U j b K C R i f) in M :=
  ⟪(Same_d(i,j) ∧ f ∈ R) ∨
    ∃ x A p q, Cell_d(U,i,x,A) ∧ Leg_d(U,i,j,p) ∧ q ∈ R ∧ PickProduct_d(D,K,C,x,b,p,q,f)⟫

/-- The last stage of the old table is j, its endpoint is a, and the
new endpoint b lies in the given lower diagram of height N. -/
structure UpperStep (Z : M.Models ZF) (D N U H j a b m R W K C : M.Domain) : Prop where
  stage : Stage Z D N
  ord : M.IsOrdinal H
  succ : M.SuccessorOf H j
  old : Stages_d D U H
  last : ∃ A, Cell_d U j a A
  bn : M.mem b N
  right : ∃ c, Right_d D a b c m
  family : BranchFamily D a b m R
  space : Space D N W K
  sel : CodeSelector K C

namespace UpperStep
variable (ctx : UpperStep Z D N U H j a b m R W K C)
include ctx

theoremₛ jH : M.mem j H := ctx.succ.predecessor_mem

theoremₛ ab : M.mem a b := by
  obtain ⟨_,h⟩ := ctx.right
  exact h.grows (ctx.family.map _ ctx.family.right)

theoremₛ idx (t : Arrival_d D U j b K C R i f) : M.mem i H := by
  rcases t with ⟨rfl,_⟩|⟨_,_,_,_,_,l,_⟩
  · exact ctx.jH
  exact ctx.ord.transitive _ ctx.jH _ l.1

omit ctx in
theoremₛ terminal (Z : M.Models ZF) (f : M.Domain) : Arrival_d D U j b K C R j f ↔ M.mem f R := by
  refine ⟨?_,fun h => .inl ⟨rfl,h⟩⟩
  rintro (⟨_,h⟩|⟨_,_,_,_,_,l,_⟩)
  · exact h
  exact (KP.mem_irrefl_d (ZF.modelsKP Z) j l.1).elim

theoremₛ earlier (ij : M.mem i j) (src : Cell_d U i x A) :
    Arrival_d D U j b K C R i f ↔
      ∃ p q, Leg_d U i j p ∧ M.mem q R ∧ PickProduct_d D K C x b p q f := by
  constructor
  · rintro (⟨rfl,_⟩|⟨_,_,p,q,t,l,r,s⟩)
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) _ ij).elim
    obtain ⟨rfl,rfl⟩ := ctx.old.1.eq (ctx.ord.transitive _ ctx.jH _ ij) src t
    exact ⟨p,q,l,r,s⟩
  rintro ⟨p,q,l,r,s⟩
  exact .inr ⟨x,A,p,q,src,l,r,s⟩

theoremₛ map (src : Cell_d U i x A) (t : Arrival_d D U j b K C R i f) :
    Embedding_d D x b f := by
  rcases pred_cases Z ctx.succ (ctx.idx t) with rfl|ij
  · obtain ⟨_,c⟩ := ctx.last
    obtain ⟨rfl,_⟩ := ctx.old.1.eq ctx.jH src c
    exact ctx.family.map _ ((UpperStep.terminal Z f).mp t)
  obtain ⟨_,_,_,_,s⟩ := (ctx.earlier ij src).mp t
  exact s.read.2.1

theoremₛ pick (src : Cell_d U i x A) (leg : Leg_d U i j p) (qr : M.mem q R) :
    ∃ f, PickProduct_d D K C x b p q f := by
  obtain ⟨_,c⟩ := ctx.last
  have ep := (ctx.old.row ctx.jH c).map src leg
  have ox := ctx.old.ord (ctx.ord.transitive _ ctx.jH _ leg.1) src
  have an := ctx.stage.down ctx.bn ctx.ab
  have xn := (ep.source_le Z ox (ctx.stage.ord.mem an)).inside ctx.stage.ord an
  exact ctx.space.pick_product ctx.stage ctx.sel xn ctx.bn ep (ctx.family.map _ qr)

private theoremₛ reassociate (src : Cell_d U i x A) (mid : Cell_d U k y B)
    (ik : Leg_d U i k f) (kj : Leg_d U k j g) (hr : M.mem h R)
    (fg : Vertical_d D x f g p) (ph : PickProduct_d D K C x b p h r)
    (gh : PickProduct_d D K C y b g h q) : Vertical_d D x f q r := by
  obtain ⟨_,c⟩ := ctx.last
  have kh := ctx.ord.transitive _ ctx.jH _ kj.1
  have ih := ctx.ord.transitive _ kh _ ik.1
  exact fg.right_assoc ph.read.2.2 gh.read.2.2
    ((ctx.old.row kh mid).map src ik) ((ctx.old.row ctx.jH c).map mid kj)
    (ctx.family.map _ hr) gh.read.2.1 (ctx.old.ord ih src) (ctx.old.ord kh mid)

/-- Precomposition preserves membership in the actual new family. -/
theoremₛ pre (src : Cell_d U i x A) (ik : Leg_d U i k f)
    (arr : Arrival_d D U j b K C R k q) :
    ∃ r, Arrival_d D U j b K C R i r ∧ Vertical_d D x f q r := by
  have kh := ctx.idx arr
  rcases pred_cases Z ctx.succ kh with rfl|kj
  · have qr := (UpperStep.terminal Z q).mp arr
    obtain ⟨r,s⟩ := ctx.pick src ik qr
    exact ⟨r,(ctx.earlier ik.1 src).mpr ⟨f,q,ik,qr,s⟩,s.read.2.2⟩
  obtain ⟨y,B,mid⟩ := ctx.old.1.cell kh
  obtain ⟨_,c⟩ := ctx.last
  obtain ⟨g,h,leg,hr,gh⟩ := (ctx.earlier kj mid).mp arr
  obtain ⟨p,pj,fg⟩ := ((ctx.old.row ctx.jH c).triple ik.1 kj src).1 _ _ ik leg
  obtain ⟨r,ph⟩ := ctx.pick src pj hr
  exact ⟨r,(ctx.earlier pj.1 src).mpr ⟨p,h,pj,hr,ph⟩,
    ctx.reassociate src mid ik leg hr fg ph gh⟩

/-- The output code r is kept unchanged when moving the middle stage. -/
theoremₛ factor_at (src : Cell_d U i x A) (ik : M.mem i k) (kh : M.mem k H)
    (arr : Arrival_d D U j b K C R i r) :
    ∃ f q, Leg_d U i k f ∧ Arrival_d D U j b K C R k q ∧ Vertical_d D x f q r := by
  rcases pred_cases Z ctx.succ kh with rfl|kj
  · obtain ⟨f,q,l,s,v⟩ := (ctx.earlier ik src).mp arr
    exact ⟨f,q,l,(UpperStep.terminal Z q).mpr s,v.read.2.2⟩
  have ij := (ctx.ord.mem ctx.jH).transitive _ kj _ ik
  obtain ⟨y,B,mid⟩ := ctx.old.1.cell kh
  obtain ⟨_,c⟩ := ctx.last
  obtain ⟨p,h,pj,hr,ph⟩ := (ctx.earlier ij src).mp arr
  obtain ⟨f,g,l,t,fg⟩ := ((ctx.old.row ctx.jH c).triple ik kj src).2 _ pj
  obtain ⟨q,gh⟩ := ctx.pick mid t hr
  exact ⟨f,q,l,(ctx.earlier kj mid).mpr ⟨g,h,t,hr,gh⟩,
    ctx.reassociate src mid l t hr fg ph gh⟩

/-- The registry is a set of ordered pairs in the model, not a family
of external selections indexed by the model's ordinals. -/
theoremₛ registry :
    ∃ F, ∀ i f, Rd_entry_d i f F ↔ Arrival_d D U j b K C R i f := by
  let I := pairs Z
  obtainₛ L, pool := ⟪K ∪ R⟫
  obtainₛ Y, add := ⟪H ∪ L⟫
  obtainₛ F, _graph, read := ⟪i, f ∈ Y | Arrival_d(D,U,j,b,K,C,R,i,f)⟫ using I
  refine ⟨F,fun i f => (read i f).trans ⟨fun e => e.2.2,fun t => ?_⟩⟩
  refine ⟨(add _).mpr (.inl (ctx.idx t)),(add _).mpr (.inr ((pool _).mpr ?_)),t⟩
  rcases t with ⟨_,r⟩|⟨_,_,_,_,_,_,_,s⟩
  · exact .inr r
  exact .inl s.read.1

end UpperStep

end InfinitaryCombinatorics.Jensen.MorassTwo
