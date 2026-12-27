import MorassTwoBottomMoves

/-! # The continuous ordinary projection of an open tower

Cofinal movement of the bottom level is equivalent to cofinal
ordinary resets in any projection. At a continuous endpoint we can
choose such a projection by taking the union of the old ordinary
arrows. The lower table has no terminal row at this point.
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

theoremₛ Projection.bottom_of_reset (ctx : Projection Z D N U V H) (rh : M.mem r H)
    (v : Reset_d V j r) : BottomMove_d U j r := by
  obtain ⟨s,a,C,c,rigid⟩ := v
  have jh := ctx.ord.transitive _ rh _ s.predecessor_mem
  obtain ⟨A,d⟩ := ctx.cell jh c
  obtain ⟨_,_,b⟩ := ctx.view.1.cell rh
  have row := ctx.row rh b
  obtain ⟨_,m,e,p,rt,_⟩ := row.step s d
  have em := row.map d p
  obtain ⟨f,h,lev⟩ := ctx.put rh d b p
  refine ⟨s,a,A,e,m,d,rt.1,?_,p,rt.2.2.1.1⟩
  intro x xe
  have xa := (ctx.up.ord jh d).transitive _ rt.1 _ xe
  have fix := rigid _ x ⟨s.predecessor_mem,_,_,b,h⟩ (lev.entry em xa (rt.2.1.1 _ xe))
  have ea := lev.arrow.eq (fix _ rt.1) (lev.entry em rt.1 rt.2.2.1.1)
  exact KP.mem_irrefl_d (ZF.modelsKP Z) _ (ea ▸ rt.1)

theoremₛ LimitProjection.bottom_iff (ctx : LimitProjection Z D N U V H L θ) :
    BottomMoves_d U H ↔ ResetsAt_d V H := by
  refine ⟨ctx.resets_at ctx.top ctx.hl,?_⟩
  intro h i ih
  obtain ⟨j,jh,ij,r,rh,p⟩ := h _ ih
  exact ⟨j,jh,ij,r,rh,ctx.bottom_of_reset rh p⟩

theoremₛ Projects_d.copy_view (p : Projects_d U V H) (same : Copies_d H V W) :
    Projects_d U W H := by
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro i ih
    obtain ⟨_,_,c⟩ := p.1.cell ih
    exact ⟨_,_,(same _ ih _ _).mpr c⟩
  · intro i ih u A w B c d
    exact p.1.eq ih ((same _ ih _ _).mp c) ((same _ ih _ _).mp d)
  · intro i ih a A c
    obtain ⟨_,d⟩ := p.2.1 _ ih _ _ c
    exact ⟨_,(same _ ih _ _).mpr d⟩
  intro j jh i ij a A b B c d f
  exact (show Map_d W i j f ↔ Map_d V i j f from
    ⟨same.back.leg jh,same.leg jh⟩).trans (p.2.2 _ jh _ ij _ _ _ _ c d f)

theoremₛ OpenTower_d.ordinary (p : OpenTower_d (pairs Z) κ D θ U H)
    (root : Rooted_d U H) (gh : M.SuccessorOf G H) :
    ∃ V, ProjectionAt_d D θ U V H G θ ∧ ∀ i f, Map_d V i H f → OldMap_d V H i f := by
  obtain ⟨_,lh,_,lt,d,_,s,_,cof,_⟩ := p
  have low : Stage Z D θ := ⟨lt.1,d⟩
  obtain ⟨W,v,t⟩ := s.project low lh.1 cof.1 root
  have st : Stage Z W H := ⟨lh.1,t⟩
  have ctx : Projection Z D θ U W H := ⟨low,lh.1,s,cof.1,v⟩
  have row : UnionRow Z W H θ := by
    refine ⟨⟨st,lh⟩,Initial.inclusions st,lt.1,fun x => ⟨?_,?_⟩⟩
    · intro xt
      obtain ⟨i,ih,_,_,c,xa⟩ := cof.2 _ xt
      obtain ⟨_,e⟩ := v.2.1 _ ih _ _ c
      exact ⟨i,ih,_,_,e,xa⟩
    rintro ⟨i,ih,_,_,e,xa⟩
    obtain ⟨_,c⟩ := ctx.cell ih e
    exact lt.1.transitive _ (cof.1 _ ih _ _ c) _ xa
  obtain ⟨A,read⟩ := row.registry
  obtain ⟨V,add⟩ := append_row Z W H θ A
  have top := add.stage st (row.at_registry read).1 gh
  have old : DirectLower_d W H V := ⟨θ,A,add,read⟩
  exact ⟨V,⟨lt.1,d,lh,s,cof.1,v.copy_view add.1,top.ord,top.diag,
    gh.predecessor_mem,A,add.last⟩,fun _ _ => old.old Z lh.1⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
