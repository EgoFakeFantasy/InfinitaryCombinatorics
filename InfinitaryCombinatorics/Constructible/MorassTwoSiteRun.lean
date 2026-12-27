import InfinitaryCombinatorics.Constructible.MorassTwoLimitChange
import MorassTwoSiteLaw

/-! # Transfinite realization of marked ordinal diagrams

The input specifies only ordinals and their coherent comparisons,
apart from the starting marked tower. Each successor is built by the
change construction. At a limit the previous stages themselves give
the marked cone, including when the limit has countable cofinality.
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

variable {Γ Λ : M.Domain}

theoremₛ OrdinalPlan_d.realize (plan : OrdinalPlan_d κ Γ B) (base : Base Z ω κ)
    (init : InitialSite_d (pairs Z) κ B Γ D U i x f) :
    ∃ P, SiteSequence_d (pairs Z) κ B D U i x f Γ P := by
  apply site_choice base plan.1
  intro h P hg ctx
  by_cases ne : ∃ l, M.mem l h
  · obtain ⟨β,C,ch⟩ := plan.rows.cell hg
    have bk := plan.small hg ch
    rcases Fine.ordinal_step Z ctx.seq.1 ne with ⟨l,lh,hl⟩|lim
    · obtain ⟨R,_,_,_,_,p,v,_⟩ := ctx.atSite _ lh
      obtain ⟨_,_,c,ya⟩ := v.2.2.1
      obtain ⟨_,_,src,_⟩ := v.1.top c
      have root := (Keeps_d.ident R _ _).1.rooted v.2.1 Z base.ord
        (v.1.small base.ord) src.2.2.2.2.1
      have lg := plan.1.transitive _ hg _ lh
      obtain ⟨_,_,cl⟩ := plan.rows.cell lg
      obtain ⟨_,m⟩ := plan.leg hg lh
      obtain ⟨_,_,_,_,_,step⟩ := src.change base root ya (base.ord.mem (plan.small lg cl))
        bk (v.2.2.2 _ _ cl) (plan.arrow hg cl ch m)
      exact ⟨_,_,_,_,_,step.next base.ord plan hg ctx hl p c ch m⟩
    obtain ⟨_,clock,_⟩ := ctx.clock base.ord lim
    obtain ⟨_,_,_,op,a⟩ := clock.short base (plan.2.1 _ hg)
    obtain ⟨_,_,s⟩ := a.index
    obtain ⟨_,r⟩ := s.graph plan hg
    obtain ⟨_,_,_,done⟩ := op.change_limit base a.root a.moves (base.ord.mem bk)
      (s.cone plan hg ch r)
    exact ⟨_,_,_,_,_,s.close plan hg ch r done⟩
  have z : ∀ t, ¬ M.mem t h := fun _ m => ne ⟨_,m⟩
  exact ⟨D,U,i,x,f,init _ hg z,⟨fun _ m => (z _ m).elim,
    fun lim => (ne lim.2.1).elim⟩,fun _ => ⟨rfl,rfl,rfl,rfl,rfl⟩⟩

theoremₛ siteLaw_models (h : M.Models ZFC) : M.SatisfiesSentence siteLaw := by
  let Z := ZFC.models_zf_l h
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (morassTwoSiteLaw_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro ω κ Γ B D U i x g hw wk reg plan init
  have base : Base Z ω κ := ⟨h,hw,wk,reg⟩
  obtain ⟨P,r⟩ := plan.realize base init
  refine ⟨P,r,?_⟩
  rintro rfl
  exact r.run.complete base plan

theoremₛ siteLaw_derives : Derives ZFC siteLaw :=
  of_models (.zf .extensionality) fun _ => siteLaw_models

theoremₛ siteLaw_in_L_derives : Derives ZF (inL siteLaw) :=
  in_L _ fun _ h => siteLaw_models (js_zfc_l (lZF h) (h.2 _ .constructible))

end InfinitaryCombinatorics.Jensen.MorassTwo
