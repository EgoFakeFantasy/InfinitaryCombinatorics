import Formalizations.CHBracket.ColorRequests
import Formalizations.CHBracket.MixedAssignments

/-!
# Continuing into a prescribed set of colours

For all selected assignments the returned value forces the colour
constraint. A continuation may be taken over the first-coordinate
generic, or over any admissible earlier generic meeting the parent's
value. The parent and the earlier generic are fixed before the child.
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

namespace Alternating
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.Model.Forcing.Internal
variable {S : Structure.{1}} (Z : S.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "pairs" => kpair_interpretation_l S (And.left Z) (KP.exists_pair (ZF.modelsKP zf))

namespace Cuts
variable {w κ : S.Domain}

namespace Lifted.Tables
variable {T : Lifted S κ w} (C : T.Tables)
variable {i j p q a b d e f r s x y : S.Domain}
variable (π : Hom C.marking)
variable {N E I D B F U V A : S.Domain}
variable {H K W X : S.Domain} (c : T.Paint d)
open Palette

def Decides (K W F : S.Domain) :=
  ∀ x V p, S.mem x W → Rd_entry_d x V F → S.mem p V →
    Shade_d (S := S) T.second.B T.second.R c.second κ T.κ₁ K p

def Continuations (K W N E I D : S.Domain) : Prop :=
  ∃ B F, π.Requests T.D.U N E I D B ∧ π.Labelling T.D.U N E I D B F ∧ Decides c K W F ∧
    (∀ x i e r s U, Rd_entry_d x i I → Rd_entry_d x e D → KPair_d S e r s →
      Rd_entry_d x U F → ∀ Y G, C.Admissible Y G κ → T.M₂.Points G r → C.Enters G κ i e U) ∧
    ∀ x i U, Rd_entry_d x i I → Rd_entry_d x U F →
      ∀ Y G, C.Admissible Y G i → (∃ p, T.M₂.Points G p ∧ S.mem p U) →
        ∀ y j e V, Rd_entry_d x y E → Rd_entry_d y j I → Rd_entry_d y e D →
          Rd_entry_d y V F → C.Enters G i j e V

theorem continuations (h : C.Colours π c H) (s : S.MemberSubset K d)
    (g : C.source.Sum H K V) (t : C.Tree N E I D) (l : C.Selected W I D V) :
    C.Continuations π c K W N E I D := by
  obtain ⟨U,B,u,v,b⟩ := C.requests π c h s g t l
  obtain ⟨F,f,a,z⟩ := C.common π v t.fin t.inc
  refine ⟨B,F,v,f,?_,a,z⟩
  intro x V p m r k
  have j := (f.1.bound_l r).1
  obtain ⟨i,_,y⟩ := v.cuts.2.1 _ j
  obtain ⟨e,_,w⟩ := v.product.2.1 _ j
  obtain ⟨A,_,q⟩ := v.goals.2.1 _ j
  have eq := b _ _ m q
  subst A
  exact ((u p).mp ((f.2.1 _ _ _ _ _ y w q r).2.1 _ k)).2

def Handles (H : S.Domain) :=
  C.Colours π c H ∧ C.source.Partition d H ∧
  ∀ K, S.MemberSubset K d → ∃ U V, S.mem U T.D.U ∧ C.Band c K U ∧ π.Maps U V ∧
    C.source.Sum H K V ∧ ∀ W N E I D, C.Tree N E I D → C.Selected W I D V →
      C.Continuations π c K W N E I D

theorem handles : ∃ H, C.Handles π c H := by
  obtain ⟨H,h,f⟩ := C.colours π c
  refine ⟨H,h,f,fun _ s => ?_⟩
  obtain ⟨U,V,t,g,u,v⟩ := C.project_colours π c h s
  exact ⟨U,V,t,g,u,v,fun _ _ _ _ _ => C.continuations π c h s v⟩

end Lifted.Tables
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
