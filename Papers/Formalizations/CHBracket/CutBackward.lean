import Formalizations.CHBracket.CutAssignments

/-!
# Solving the assignment recursion in the ground

An extension at an arbitrary last missing node suffices. No enumeration
of the nodes by external natural numbers occurs.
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
variable {J i j p q a b c x y : S.Domain}
variable {B R L I N E K A F G U V W X D Y : S.Domain}

namespace Backward

include Z in
theoremₛ solve (wf : Founded S N E)
    (step : ∀ F, Labelling_d (S := S) B R L I N E K A F →
      ∀ x, S.mem x N → (∀ y, S.mem y N → Rd_entry_d x y E → ∃ V, Rd_entry_d y V F) →
        ∃ U, S.mem U K ∧ Rd_entry_d x U A ∧
          ∀ y, S.mem y N → Rd_entry_d x y E → ∃ V, Rd_entry_d y V F ∧
            ∀ i, Rd_entry_d x i I → Continuation_d (S := S) B R L i U V) :
    ∃ F, Fn0_d N K F ∧ Labelling_d (S := S) B R L I N E K A F := by
  obtain ⟨Y,t⟩ := KP.kprod_exists_l kp N K
  obtain ⟨F,s,h,m⟩ := maximal_labelling Z B R L I N E K A Y
  refine ⟨F,⟨fun z k => (t z).mp (s _ k),?_,fun _ k _ _ _ _ u v =>
    (h _ k _ u).2.2.1 _ v⟩,h⟩
  intro n k
  by_contra no
  obtainₛ X, a := ⟪x ∈ N | ¬ ∃ U, rd_entry0_sat_l(x,U,F)⟫
  obtain ⟨x,l,r⟩ := wf X (fun _ u => ((a _).mp u).1) ⟨n,(a n).mpr
    ⟨k,fun ⟨U,u⟩ => no ⟨U,(h n k U u).1,u⟩⟩⟩
  obtain ⟨j,gap⟩ := (a _).mp l
  obtain ⟨U,b,u,y⟩ := step F h _ j
    (fun _ e g => Classical.byContradiction fun w => r _ ((a _).mpr ⟨e,w⟩) g)
  obtain ⟨p,c⟩ := pairs.total x U
  obtain ⟨G,g⟩ := KP.exists_insert kp F p
  have sub : S.MemberSubset G Y := fun _ a' =>
    ((g _).mp a').elim (s _) (fun eq => eq.symm ▸ (t p).mpr ⟨x,j,U,b,c⟩)
  have ext : S.MemberSubset F G := fun _ a' => (g _).mpr (.inl a')
  have v : Labelling_d (S := S) B R L I N E K A G := by
    apply insert_label h gap b u y
    intro z V
    constructor
    · rintro ⟨d,q,e⟩
      rcases (g d).mp e with f|rfl
      · exact .inl ⟨d,q,f⟩
      exact .inr (pairs.injective q c)
    rintro (t'|⟨rfl,rfl⟩)
    · exact Marking.subset ext t'
    exact ⟨p,c,(g p).mpr (.inr rfl)⟩
  exact gap ⟨U,p,c,m G sub v ext p ((g p).mpr (.inr rfl))⟩

def Branching (S : Structure.{1}) (Z : S.Models ZFC) (w N E : S.Domain) : Prop :=
  ∀ x, S.mem x N → ∃ A, Finite_d (pairing Z) w A ∧
    ∀ y, S.mem y A ↔ S.mem y N ∧ Rd_entry_d x y E

end Backward
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
