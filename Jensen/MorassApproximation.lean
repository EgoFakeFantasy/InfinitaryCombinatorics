import MorassNumberedRows

/-! # Finite tests along a cofinal family of smaller seeds

A request may specify finitely many members of the limiting hull
and a lower bound on the seed. Keeping the finite support of the
active instruction lets the same test run in a smaller hull.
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

def Approximates (Z : M.Models ZF) (ω i X : M.Domain)
    (P : M.Domain → M.Domain → Prop) : Prop :=
  ∀ a, M.mem a i → Requests Z ω X fun Y =>
    M.MemberSubset Y X ∧ ∃ j, M.mem j i ∧ M.mem a j ∧ P j Y

namespace Approximates
variable {P₀ Q₀ : M.Domain → M.Domain → Prop}

theoremₛ imply (req : Approximates Z ω i X P₀)
    (f : ∀ j Y, P₀ j Y → Q₀ j Y) : Approximates Z ω i X Q₀ :=
  fun _ m => (req _ m).imply fun _ r => by
    obtain ⟨sub,j,n,v,p⟩ := r
    exact ⟨sub,j,n,v,f j _ p⟩

theoremₛ mark (req : Approximates Z ω i X P₀)
    (hw : M.IsOmega ω) (ax : M.mem α X) :
    Approximates Z ω i X (fun j Y => M.mem α Y ∧ P₀ j Y) :=
  fun _ m => ((req _ m).mark hw ax).imply fun _ r => by
    obtain ⟨n,sub,j,u,v,p⟩ := r
    exact ⟨sub,j,u,v,n,p⟩

theoremₛ finite (req : Approximates Z ω i X P₀)
    (hw : M.IsOmega ω) (fq : Finite_d (pairs Z) ω q) (qx : M.MemberSubset q X) :
    Approximates Z ω i X (fun j Y => M.MemberSubset q Y ∧ P₀ j Y) := by
  intro a ai t ft tx
  obtainₛ Q, un := ⟪t ∪ q⟫
  have sub : M.MemberSubset Q X := fun _ m => ((un _).mp m).elim (tx _) (qx _)
  obtain ⟨Y,r,s,j,u,v,p⟩ := req a ai Q (ZF.finite_union_l (pairs Z) Z hw ft fq un) sub
  exact ⟨Y,fun _ m => r _ ((un _).mpr (.inl m)),s,j,u,v,
    fun _ m => r _ ((un _).mpr (.inr m)),p⟩

theoremₛ sample (req : Approximates Z ω i X P₀)
    (src : Basis Z ω U B W s) (t : Sample_d (pairs Z) ω h U W s X r q) :
    Approximates Z ω i X (fun j Y => Sample_d (pairs Z) ω h U W s Y r q ∧ P₀ j Y) := by
  obtain ⟨⟨e,es,⟨a,b,g,ax⟩,p⟩,fq,qu,qx,hq⟩ := t
  have fa := (src.top.read es g).2.2.1
  apply ((req.finite src.hw fq qx).finite src.hw fa ax).imply
  rintro j Y ⟨ay,qy,m⟩
  exact ⟨⟨⟨e,es,⟨a,b,g,ay⟩,p⟩,fq,qu,qy,hq⟩,m⟩

theoremₛ one (req : Approximates Z ω i X P₀) (hw : M.IsOmega ω) (il : M.IsLimitOrdinal i) :
    ∃ Y, M.MemberSubset Y X ∧ ∃ j, M.mem j i ∧ P₀ j Y := by
  obtain ⟨a,m⟩ := il.2.1
  obtain ⟨Y,s,j,n,_,p⟩ := (req _ m).take hw
  exact ⟨Y,s,j,n,p⟩

end Approximates

end InfinitaryCombinatorics.Jensen.Morass
