import MorassLimitStep
import YesMetaZFC.SetTheory.Card.Properties.SuccessorRegularity

/-! # Sizes of path segments

At any fixed row the paths already visible below a common endpoint
are distinguished by a single coordinate. Their union over all rows
is the entire initial segment, even if paths first separate arbitrarily
late.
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

set_predicate Visibility_d / visibility_m (D q i p) in M :=
  ⟪∃ x, Shadow_d(D,p,q,i,x)⟫

theoremₛ Line.segment (ctx : Line Z D h P) (base : Base Z ω κ)
    (hk : M.mem h κ) (width : ∀ i, M.mem i h → ∀ u B, Cell_d D i u B → M.mem u κ)
    (mq : M.mem q P) (sub : ∀ p, M.mem p A → M.mem p P ∧ UnderPath_d D p q) :
    Few_d (pairs Z) κ A := by
  let ρ : Env M 2 := (⟨fun _ => D,fun _ => D⟩ : Env M 1) |>.push q
  let φ : BinarySchema 2 := {code := closedₛ visibility_m (.bound 3) (.bound 2) (.bound 1) .newest}
  have read i p : φ.denote ρ i p ↔ Visibility_d D q i p :=
    readₛ visibility_sat_l Z.1 ..
  apply base.cover φ ρ (few_mem Z hk)
  · intro i ih X cut
    obtain ⟨u,B,c⟩ := ctx.cell ih
    let I := pairs Z
    obtainₛ F, fn, entry := ⟪p ∈ X ↦ x ∈ u | Shadow_d(D,p,q,i,x)⟫ using I
    case total =>
      intro p px
      exact (read _ _).mp ((cut p).mp px).2
    case unique =>
      intro p px x y a b
      exact (ctx.path (sub p ((cut p).mp px).1).1).eq a.entry b.entry
    case bound =>
      intro p x px a
      exact ctx.point ih c ((ctx.path (sub p ((cut p).mp px).1).1).point a.entry)
    refine ⟨u,width _ ih _ _ c,F,fn,?_⟩
    intro p r x e f
    obtain ⟨px,s⟩ := (entry _ _).mp e
    obtain ⟨rx,t⟩ := (entry _ _).mp f
    exact ctx.shadow_unique (ctx.path (sub p ((cut p).mp px).1).1)
      (ctx.path (sub r ((cut r).mp rx).1).1) (ctx.path mq) s t
  intro p pa
  obtain ⟨mp,a⟩ := sub _ pa
  rcases a with rfl|⟨i,x,_,s⟩
  · obtain ⟨i,ih⟩ := ctx.lim.2.1
    obtain ⟨x,ix⟩ := (ctx.path mp).get ih
    exact ⟨i,ih,(read _ _).mpr ⟨x,self_shadow _ ix⟩⟩
  exact ⟨i,(ctx.path mp).idx s.1,(read _ _).mpr ⟨x,s.shadow⟩⟩

theoremₛ Line.small (ctx : Line Z D h P) (base : Base Z ω κ)
    (hk : M.mem h κ) (width : ∀ i, M.mem i h → ∀ u B, Cell_d D i u B → M.mem u κ)
    (size : Few_d (pairs Z) κ Q) (sub : M.MemberSubset Q P)
    (cof : ∀ p, M.mem p P → ∃ q, M.mem q Q ∧ UnderPath_d D p q) :
    Few_d (pairs Z) κ P := by
  let ρ : Env M 1 := ⟨fun _ => D,fun _ => D⟩
  let φ : BinarySchema 1 := {code := closedₛ underPath_m (.bound 2) .newest (.bound 1)}
  have read q p : φ.denote ρ q p ↔ UnderPath_d D p q :=
    readₛ underPath_sat_l Z.1 ..
  apply base.cover φ ρ size
  · intro q mq X cut
    apply ctx.segment base hk width (sub _ mq)
    exact fun p px => ((cut _).mp px).imp id (read _ _).mp
  intro p mp
  obtain ⟨q,mq,s⟩ := cof _ mp
  exact ⟨q,mq,(read _ _).mpr s⟩

theoremₛ Base.next (base : Base Z ω κ) (ht : M.IsHartogsNumber (pairs Z) θ κ) :
    M.mem κ θ ∧ Base Z ω θ := by
  have kθ := (ht.2 _ base.ord).mpr (ZF.exists_inclusionInjection Z (pairs Z) (sub_id _))
  exact ⟨kθ,base.choice,base.hw,ht.1.transitive _ kθ _ base.wk,
    ZFC.hartogs_regular_l (pairs Z) base.choice base.hw
      ⟨base.reg.isCardinal,ZF.exists_inclusionInjection Z (pairs Z) (base.ord.transitive _ base.wk)⟩ ht⟩

end InfinitaryCombinatorics.Jensen.Morass
