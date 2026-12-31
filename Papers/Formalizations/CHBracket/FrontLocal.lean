import Formalizations.CHBracket.FrontTargets
import Formalizations.CHBracket.TailFronts

/-!
# A local problem entirely in the extension

A protected refinement supplies a finite tree. Only the terminal labels
must be inspected. All graph encoding, lifting and gluing are automatic.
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
open Blend
variable {k B R L F D V X Y r s t u v z a' b' p' q' u' x' y' : S.Domain}
variable {M N O E H G A T W U Z₀ m n e f g h₀ l i' j' m' n' s' t' r' v' z' : S.Domain}
open Palette
open Grading
variable {π : Filtration S} {P : Run S π.k} {Δ : Grading π P F E M N}
variable {α β γ δ θ η Y₀ X₀ K H₀ Q₀ D₀ V₀ L₀ U₀ G₀ J₀ n₀ p₀ q₀ r₀ i₀ j₀ : S.Domain}
open ReadingRows
variable {C P₀ P₁ D₁ T₁ H₁ L₁ H₂ V₁ Y₁ F₁ Z₁ c₀ d₀ a₀ b₀ x₀ y₀ t₀ u₀ l₀ : S.Domain}
variable {g₀ : Grades π w}
open Reading

namespace TailSystem
variable (τ : TailSystem π)

def Meets (g₀ : Grades π w) (p C : S.Domain) (test : S.Domain → Prop) :=
  ∃ s, S.mem s τ.Q ∧ g₀.Save C p s ∧ ∃ a U,
    g₀.Branches τ.α a C U ∧ Rd_entry_d s C U ∧
    ∀ q D, Rd_entry_d q D U → (∀ z, ¬ S.mem z D) → test q

theorem meet_below (b : g₀.BackOf τ.α C) (pb : τ.Le p r)
    {test : S.Domain → Prop}
    (h : ∀ q, S.mem q τ.Q → π.Le q r → τ.Meets g₀ q C test) :
    τ.Meets g₀ p C test := by
  obtain ⟨a,ga,q,hq,t,l⟩ := pb
  obtain ⟨s,v,u,z⟩ := h _ ((τ.live _).mpr ⟨hq,_,ga,t.2⟩) l
  exact ⟨s,v,g₀.save_trans (g₀.rebase_save b t.1) u,z⟩

end TailSystem
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open InfinitaryCombinatorics.Forcing InfinitaryCombinatorics.Forcing.Boolean
open Cardinal Cubical Cubical.Ramsey

variable {κ : Cardinal.{0}}
open CountableModels CountableModels.SetForcing Constructible.Universe
variable {M : Structure.{1}}
open Cubical.Ramsey.Relative Cubical.Ramsey.Relative.Alternating
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport

namespace Mixed
variable (A : Mixed M)
open Cuts YesMetaZFC.SetTheory.InnerModel

namespace Setup
variable {A : Mixed M} {d : M.Domain} {c : A.N.Domain} (t : A.Setup d c)
open Independent

namespace Product
variable {t : A.Setup d c} (P : t.Product)
variable {p q B U V H W : A.N.Domain} {r s x y z a b i j X Y : M.Domain}
open ReadingRows Axiomatization
variable {g₀ : t.GradingData} {i₀ m₀ n₀ r₀ p₀ q₀ F₀ C₀ : M.Domain}
variable {F C Z n j' i' p' q' : A.N.Domain}
open Cuts.Reading Cuts.Packing
variable {Q R O G h a' b' : A.N.Domain} {K L N E I D T : M.Domain}
variable {C₁ A₀ U₀ V₀ B₀ T₀ a₀ b₀ j₀ t₀ v₀ : M.Domain}
variable {r' s' t' v' x' y' : A.N.Domain}

theorem checked_budget (m : g₀.first.Budget A₀) : g₀.actual.Budget (A.e A₀) :=
  ⟨A.mask_iff.mp m.1,A.finite_checked m.2⟩

theorem checked_back (m : g₀.first.BackOf A.length A₀) : g₀.actual.BackOf (A.e A.length) (A.e A₀) := by
  intro i ei j hj v
  obtain ⟨r,e,rfl⟩ := (A.map.full g₀.first.E _).mp ei
  obtain ⟨s,h,rfl⟩ := (A.map.full A.P.ω _).mp hj
  exact (m _ e _ h (A.entry_iff.mpr v)).imp (congrArg A.e) A.mem_iff.mpr

theorem terminal_pattern
    (e : P.system.Meets g₀.actual (A.e p₀) (A.e A₀) (P.Terminal K Z F G r' U)) :
    ∃ b N E I D W, t.C.Pattern b N E I D W ∧ t.G b ∧ P.Faces K N I D W Z F G r' ∧
      P.Corners W D Z r' U ∧ P.ProtectedFront g₀ p₀ A₀ N E I D := by
  obtain ⟨s,h,v,a,Y,u,x,t'⟩ := e
  obtain ⟨s₀,_,rfl⟩ := (P.tail _).mp h
  have ga := P.system.at_root h (u.nodes _ _ x).2.1
  obtain ⟨b,g,rfl⟩ := (P.filter _).mp ga
  obtain ⟨V,l,rfl⟩ := expansion (g₀ := g₀) u
  obtain ⟨N,E,I,D,T,o⟩ := t.C.layout l (t.gen.proper _ g).1 t.amalgamation.2.1
  obtain ⟨W,y,f,c'⟩ := P.designate (g₀ := g₀) o U (by
    intro q C _ a empty
    refine t' _ _ (A.entry_iff.mp a) ?_
    intro z hz
    obtain ⟨j,k,_⟩ := (A.map.full _ _).mp hz
    exact empty _ k)
  obtain ⟨j,ij,d'⟩ := o.realize _ _ (A.entry_iff.mpr x)
  exact ⟨b,N,E,I,D,W,y,g,f,c',T,j,o.grafts,ij,
    fun _ _ k => g₀.first.save_trans (A.save_iff.mpr v) (d' _ k)⟩

def LocalRequests (g₀ : t.GradingData) (K : M.Domain) (B Z O F G U : A.N.Domain) :=
  ∀ p, A.N.mem p P.Q → t.successorOrder.Le p B →
    ∀ C, g₀.actual.Budget C → g₀.actual.BackOf (A.e A.length) C →
      ∀ Y, P.Address Z O Y → ∃ r, A.N.mem r Y ∧
        P.system.Meets g₀.actual p C (P.Terminal K Z F G r U)

theorem requests (l : P.LocalRequests g₀ K B Z O F G U) : P.Requests g₀ K B Z O F G U := by
  intro p _ pb C m h Y y
  obtain ⟨a,g,q,hq,t',u⟩ := pb
  obtain ⟨r,i,s,j,v,b⟩ := l q ((P.system.live _).mpr ⟨hq,_,g,t'.2⟩) u _
    (checked_budget (g₀ := g₀) m) (checked_back (g₀ := g₀) h) Y y
  have e := g₀.actual.rebase_save (checked_back (g₀ := g₀) h) t'.1
  exact ⟨r,i,P.terminal_pattern (g₀ := g₀) ⟨s,j,g₀.actual.save_trans e v,b⟩⟩

end Product
end Setup
end Mixed
end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end
