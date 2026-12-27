import InfinitaryCombinatorics.Constructible.MorassTwoForestStart

/-! # Realization along many branches with one site per stage

All sites use one internal recursive history. At a successor the most
recent tower supplies a stored version of the chosen parent's marking.
At a limit the cone uses only the incoming comparisons.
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

variable {Γ : M.Domain}

theoremₛ ForestPlan_d.realize (plan : ForestPlan_d κ Γ B) (base : Base Z ω κ)
    (init : InitialSite_d (pairs Z) κ B Γ D U i x f) :
    ∃ P, SiteSequence_d (pairs Z) κ B D U i x f Γ P := by
  apply site_choice base plan.1
  intro h P hg ctx
  by_cases ne : ∃ l, M.mem l h
  · obtain ⟨β,C,ch⟩ := plan.rows.cell hg
    have bk := plan.small hg ch
    rcases Fine.ordinal_step Z ctx.seq.1 ne with ⟨l,lh,hl⟩|lim
    · obtain ⟨R,_,_,_,_,p,v,_⟩ := ctx.atSite _ lh
      obtain ⟨_,_,c⟩ := v.1.last
      obtain ⟨_,_,src,_⟩ := v.1.top c
      have root := (Keeps_d.ident R _ _).1.rooted v.2.1 Z base.ord
        (v.1.small base.ord) src.2.2.2.2.1
      obtain ⟨_,_,last⟩ := plan.parent hg hl
      obtain ⟨_,_,_,_,_,q,_⟩ := ctx.atSite _ last.1.1
      have rg := plan.1.transitive _ hg _ last.1.1
      obtain ⟨_,_,cr⟩ := plan.rows.cell rg
      obtain ⟨xa,mk⟩ := ctx.old_mark q p ((Le_d.pred Z hl).mp last.1.1) base.ord cr c
      obtain ⟨_,_,_,_,_,step⟩ := src.change base root xa (base.ord.mem (plan.small rg cr))
        bk mk (plan.arrow hg cr ch last.1)
      exact ⟨_,_,_,_,_,step.fork base.ord plan hg ctx hl p c q ch last⟩
    obtain ⟨_,clock,_⟩ := ctx.clock base.ord lim
    obtain ⟨_,_,_,op,a⟩ := clock.short base (plan.2.1 _ hg)
    obtain ⟨_,_,raw⟩ := a.index
    obtain ⟨_,_,s⟩ := raw.prune plan hg
    obtain ⟨_,r⟩ := s.graph plan hg
    obtain ⟨_,_,_,done⟩ := op.change_limit base a.root a.moves (base.ord.mem bk)
      (s.cone plan hg ch r)
    exact ⟨_,_,_,_,_,s.close plan hg ch r done⟩
  have z : ∀ t, ¬ M.mem t h := fun _ m => ne ⟨_,m⟩
  exact ⟨D,U,i,x,f,init _ hg z,⟨fun _ m => (z _ m).elim,
    fun lim => (ne lim.2.1).elim⟩,fun _ => ⟨rfl,rfl,rfl,rfl,rfl⟩⟩


theoremₛ ForestPlan_d.build (plan : ForestPlan_d κ Γ B) (base : Base Z ω κ) :
    ∃ D U i x f P E T, SiteSequence_d (pairs Z) κ B D U i x f Γ P ∧
      ForestTable_d (pairs Z) κ Γ B P E T := by
  obtain ⟨_,_,_,_,_,a⟩ := plan.initial base
  obtain ⟨P,r⟩ := plan.realize base a
  obtain ⟨_,_,out⟩ := r.run.forest base plan.2.1
  exact ⟨_,_,_,_,_,P,_,_,r,out⟩

theoremₛ forestLaw_models (h : M.Models ZFC) : M.SatisfiesSentence forestLaw := by
  let Z := ZFC.models_zf_l h
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (morassTwoForestLaw_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro ω κ Γ B hw wk reg plan
  have base : Base Z ω κ := ⟨h,hw,wk,reg⟩
  refine ⟨plan.initial base,?_⟩
  intro D U i x g init
  obtain ⟨P,r⟩ := plan.realize base init
  obtain ⟨_,_,out⟩ := r.run.forest base plan.2.1
  exact ⟨P,_,_,r,out⟩

theoremₛ forestLaw_derives : Derives ZFC forestLaw :=
  of_models (.zf .extensionality) fun _ => forestLaw_models

theoremₛ forestLaw_in_L_derives : Derives ZF (inL forestLaw) :=
  in_L _ fun _ h => forestLaw_models (js_zfc_l (lZF h) (h.2 _ .constructible))

end InfinitaryCombinatorics.Jensen.MorassTwo
