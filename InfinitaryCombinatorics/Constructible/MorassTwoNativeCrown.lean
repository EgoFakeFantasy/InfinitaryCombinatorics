import InfinitaryCombinatorics.Constructible.MorassTwoNativeSites
import InfinitaryCombinatorics.Constructible.MorassTwoCrown

/-! # The spectrum of embeddings in the row at κ

Read a mark on the actual critical row as a native order embedding. The
successor bound throughout is the one computed in the given model.
-/

noncomputable section
namespace InfinitaryCombinatorics.Constructible
open Set Cardinal Ordinal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Jensen InfinitaryCombinatorics.Jensen.Morass
open InfinitaryCombinatorics.Jensen.Square InfinitaryCombinatorics.Jensen.MorassTwo
open InfinitaryCombinatorics.MorassTwo

universe u v
namespace Ordinals

variable {M : Structure.{v}} {E : Ordinals.{u,v} M} {κ θ δ ν : Ordinal.{u}}
variable {Γ B P D T J Y L F W g : M.Domain} {d : OrdinalDiagram κ κ}

def CriticalMark (E : Ordinals.{u,v} M) (κ θ : Ordinal.{u}) (F W g : M.Domain)
    (p : δ.ToType ↪o ν.ToType) : Prop :=
  ν < θ ∧ TowerAt_d (pairs E.zf) (E.val θ) F W (E.val κ) ∧
    Pt_d W (E.val κ) (E.val κ) ∧ (∃ A, Cell_d F (E.val κ) (E.val ν) A) ∧ E.Represents g p

theorem criticalMark_iff :
    MarkAtKappa_d (pairs E.zf) (E.val κ) (E.val θ) (E.val δ) F W g ↔
      ∃ ν : Ordinal.{u}, ∃ p : δ.ToType ↪o ν.ToType, E.CriticalMark κ θ F W g p := by
  constructor
  · intro v
    obtain ⟨_,_,m,c,a⟩ := v.width (E.ordinal θ)
    obtain ⟨ν,l,rfl⟩ := (E.members θ _).mp m
    obtain ⟨p,u⟩ := represents_iff.mpr a
    exact ⟨ν,p,l,v.1,v.2.1,⟨_,c⟩,u⟩
  rintro ⟨ν,p,_,top,pt,⟨A,c⟩,r⟩
  exact ⟨top,pt,E.val ν,A,c,r.arrow⟩

theorem critical_spectrum (base : Base E.zf (E.val omega0) (E.val κ))
    (ht : M.IsHartogsNumber (pairs E.zf) (E.val θ) (E.val κ)) :
    δ < θ ↔ ∃ F W g, ∃ ν : Ordinal.{u}, ∃ p : δ.ToType ↪o ν.ToType,
      E.CriticalMark κ θ F W g p := by
  rw [← E.lt,mark_at_kappa_iff base ht (E.ordinal δ)]
  exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => criticalMark_iff

end Ordinals
end InfinitaryCombinatorics.Constructible
