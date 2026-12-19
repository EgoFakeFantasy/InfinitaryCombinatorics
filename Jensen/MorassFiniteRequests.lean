import MorassWitnessClub

/-! # Assembling finite requests at a closure point

The predicate on the small sets need not be monotone. The
argument enlarges the support before requesting a witness,
and reads only the part needed for that request.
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

def Requests (Z : M.Models ZF) (ω X : M.Domain) (P : M.Domain → Prop) : Prop :=
  ∀ q, Finite_d (pairs Z) ω q → M.MemberSubset q X → ∃ D, M.MemberSubset q D ∧ P D

namespace Requests
variable {P₀ Q₀ : M.Domain → Prop}

theoremₛ imply (h : Requests Z ω X P₀) (f : ∀ D, P₀ D → Q₀ D) :
    Requests Z ω X Q₀ := by
  intro q fq qx
  obtain ⟨D,sub,g⟩ := h q fq qx
  exact ⟨D,sub,f D g⟩

theoremₛ mark (h : Requests Z ω X P₀) (hw : M.IsOmega ω) (x : M.mem z X) :
    Requests Z ω X (fun D => M.mem z D ∧ P₀ D) := by
  intro q fq qx
  obtainₛ Q, add := ⟪q ∪ {z}⟫
  have sub : M.MemberSubset Q X := fun _ m =>
    ((add _).mp m).elim (qx _) (fun e => e.symm ▸ x)
  obtain ⟨D,r,g⟩ := h Q (ZF.finite_insert_l (pairs Z) Z hw fq add) sub
  exact ⟨D,fun _ m => r _ ((add _).mpr (.inl m)),r _ ((add _).mpr (.inr rfl)),g⟩

theoremₛ take (h : Requests Z ω X P₀) (hw : M.IsOmega ω) : ∃ D, P₀ D := by
  obtainₛ E, e := ⟪∅[M]⟫
  obtain ⟨D,_,g⟩ := h E (ZF.finite_empty_l (pairs Z) Z hw e) (fun _ m => (e _ m).elim)
  exact ⟨D,g⟩

end Requests

theoremₛ CarrierStage_d.collect (src : Basis Z ω V D R t)
    (ask : Requests Z ω X (fun P => CarrierStage_d (pairs Z) ω κ U V D R t P i Y)) :
    CarrierStage_d (pairs Z) ω κ U V D R t X i Y := by
  constructor
  · intro q fq qx b bx c cx
    obtain ⟨P,sub,cp,bp,h⟩ := ((ask.mark src.hw bx).mark src.hw cx) q fq qx
    exact h.1 q fq sub b bp c cp
  intro q fq qx r active H h
  obtain ⟨e,et,⟨a,b,g,ax⟩,pred⟩ := active
  have fa := (src.top.read et g).2.2.1
  obtainₛ Q, un := ⟪q ∪ a⟫
  have q' : M.MemberSubset Q X := fun _ m => ((un _).mp m).elim (qx _) (ax _)
  have fin := ZF.finite_union_l (pairs Z) Z src.hw fq fa un
  have got (P) (sub : M.MemberSubset Q P)
      (d : CarrierStage_d (pairs Z) ω κ U V D R t P i Y) : Supplies_d U P H q Y :=
    d.2 q fq (fun _ m => sub _ ((un _).mpr (.inl m))) r
      ⟨e,et,⟨a,b,g,fun _ m => sub _ ((un _).mpr (.inr m))⟩,pred⟩ H h
  constructor
  · obtain ⟨P,sub,d⟩ := ask Q fin q'
    exact (got P sub d).1
  intro c cx
  obtain ⟨P,sub,cp,d⟩ := ask.mark src.hw cx Q fin q'
  exact (got P sub d).2 c cp

end InfinitaryCombinatorics.Jensen.Morass
