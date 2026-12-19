import MorassSmallLayer
import MorassEndpointDichotomy

/-! # Companion locations from local injections

A cofinal supply of small layers along the trace suffices. No
single carrier or table of injections needs to belong to the
original hull.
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

variable (I : kpair_convention_l.Interpretation M) in

set_predicate SmallTrace_d / smallTraceMorass_m (ω κ β X) in M using I :=
  ⟪∀ z ∈ β, z ∈ X → ∃ α ∈ β, α ∈ X ∧ z ∈ α ∧ SmallLayer_d(ω,κ,α)⟫

variable (I : kpair_convention_l.Interpretation M) in

set_predicate SmallLimit_d / smallLimitMorass_m (ω κ β) in M using I :=
  ⟪κ ∈ β ∧ Formula.satisfies_isOrdinal_iff(β) ∧
    ∀ z ∈ β, ∃ α ∈ β, z ∈ α ∧ SmallLayer_d(ω,κ,α)⟫

theoremₛ SmallTrace_d.project (s : SmallTrace_d (pairs Z) ω κ β X)
    (hw : M.IsOmega ω) (l : Layer_d (pairs Z) ω τ U L)
    (cl : Floor_d (pairs Z) ω U X) (c : Chart Z ω U L X P S j)
    (wk : M.mem ω κ) (kb : M.mem κ β) (ki : Rd_entry_d κ i j)
    (ord : M.IsOrdinal δ) (tr : OrdinalTrace_d j P β δ) :
    SmallLimit_d (pairs Z) ω i δ := by
  have iso := c.iso
  refine ⟨(tr.2 _ _ ki).mp kb,ord,?_⟩
  intro y yd
  obtain ⟨x,xb,xx,xy⟩ := tr.back iso yd
  obtain ⟨α,ab,ax,xa,a⟩ := s _ xb xx
  obtain ⟨γ,_,gx,ag,b⟩ := s _ ab ax
  obtain ⟨V,N,Y,ctx⟩ := visible_layer hw l cl c.sub gx
    (b.2.1.1.transitive _ b.1 _ wk) b.2.1
  obtain ⟨u,ud,e⟩ := tr.forward iso ab ax
  exact ⟨u,ud,(iso.member _ _ _ _ xy e).mp xa,
    (ctx.small_iff l c wk a.1 ag ki e).mp a⟩

theoremₛ SmallTrace_d.fill (s : SmallTrace_d (pairs Z) ω κ β X)
    (hw : M.IsOmega ω) (l : Layer_d (pairs Z) ω τ U L)
    (cl : Floor_d (pairs Z) ω U Y) (yu : M.MemberSubset Y U)
    (xy : M.MemberSubset X Y) (wk : M.mem ω κ) (ky : M.mem κ Y)
    (sub : M.MemberSubset κ Y) (tb : M.mem t β) (tx : M.mem t X) :
    M.MemberSubset t Y := by
  obtain ⟨α,ab,ax,ta,a⟩ := s _ tb tx
  obtain ⟨γ,_,gx,ag,b⟩ := s _ ab ax
  obtain ⟨V,N,H,ctx⟩ := visible_layer hw l cl yu (xy _ gx)
    (b.2.1.1.transitive _ b.1 _ wk) b.2.1
  exact a.fill ctx l yu ag (xy _ ax) ky sub ta (xy _ tx)

theoremₛ Expanded.initial (ctx : Expanded Z ω U B W s κ β p i X r Y)
    (arc : Archive Z ω T A) (l : Level_d A U L B W E)
    (wk : M.mem ω κ) (local' : SmallTrace_d (pairs Z) ω κ β X) :
    ∃ δ, M.IsOrdinal δ ∧ ∀ x, M.mem x δ ↔ M.mem x β ∧ M.mem x Y := by
  obtain ⟨_,⟨_,layer⟩,base,_⟩ := arc.read.mp l
  have cl := base.closed arc.hw layer ctx.wide.1 ctx.wide.2.1.2.2.2.1
  obtain ⟨δ,read⟩ := slice_ex Z β Y
  have tr : M.TransitiveSet δ := by
    intro z zd t tz
    obtain ⟨zb,zy⟩ := (read _).mp zd
    obtain ⟨x,xb,xx,zx⟩ := ctx.cofinal zb zy
    have sub := local'.fill arc.hw layer cl ctx.wide.1 ctx.sub wk
      (ctx.sub _ ctx.small.2.1) ctx.wide.2.1.1 xb xx
    exact (read _).mpr ⟨ctx.bo.transitive _ zb _ tz,
      sub _ ((ctx.bo.mem xb).transitive _ zx _ tz)⟩
  exact ⟨δ,KP.ordinal_of_transitive_l (ZF.modelsKP Z) tr
    (fun _ m => ctx.bo.mem ((read _).mp m).1),read⟩

theoremₛ Expanded.local_companion (ctx : Expanded Z ω U B W s κ β p i X r Y)
    (arc : Archive Z ω T A) (loc : Location_d (pairs Z) ω A β U L B W E s)
    (std : Standard_d (pairs Z) ω U L B s κ p) (kl : M.IsLimitOrdinal κ)
    (wk : M.mem ω κ) (bounded : ¬ CofinalTrace_d β X)
    (small : SmallTrace_d (pairs Z) ω κ β X) :
    CompanionLocation_d (pairs Z) ω A κ β i X := by
  obtain ⟨δ,o,read⟩ := ctx.initial arc loc.1 wk small
  exact ctx.companion_of_initial arc loc std kl bounded o read

end InfinitaryCombinatorics.Jensen.Morass
