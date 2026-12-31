import Formalizations.CHBracket.MixedTailOpen
import Formalizations.CHBracket.MixedFronts

/-!
# From protected ground fronts to the vertex construction

This reduction discharges the graded partial order and its fusion. It
leaves only a finite budget for each requested front in the ground model.

Haoxuan Ye
-/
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

def ProtectedFront (g₀ : t.GradingData) (p A₀ N E I D : M.Domain) :=
  ∃ T x, Grafts t.T.first N E I D T ∧ M.mem x N ∧
    ∀ s, P.L.Tail t.G s → Rd_entry_d x s T → g₀.first.Save A₀ p s

def Requests (g₀ : t.GradingData) (K : M.Domain) (B Z O F G U : A.N.Domain) :=
  ∀ p, P.L.Tail t.G p → P.system.Le (A.e p) B →
    ∀ A₀, g₀.first.Budget A₀ → g₀.first.BackOf A.length A₀ →
      ∀ Y, P.Address Z O Y → ∃ r, A.N.mem r Y ∧ ∃ b N E I D W,
        t.C.Pattern b N E I D W ∧ t.G b ∧ P.Faces K N I D W Z F G r ∧
          P.Corners W D Z r U ∧ P.ProtectedFront g₀ p A₀ N E I D

def FiniteFronts (g₀ : t.GradingData) (H : A.N.Domain) (K L : M.Domain) :=
  ∃ a b, A.N.mem a (A.e d) ∧ A.N.mem b (A.e d) ∧ ∃ B Z O F G, P.OpenData K L B Z O F G ∧
    ∀ V U, (∀ z, A.N.mem z V ↔ z = a ∨ z = b) → Independent.Join_d (S := A.N) P.B P.V H V U →
      P.Requests g₀ K B Z O F G U

theorem displays_of_requests (v : P.system.Board g₀.actual B Q R h)
    (r : P.Requests g₀ K B Z O F G U) : P.Displays K Q R h Z O F G U := by
  intro x m n hn Y e
  obtain ⟨p,D,u,j,l,y,f⟩ := P.state_budget v m hn
  have b' : P.system.Le (A.e p) B := by
    obtain ⟨a,_,k⟩ := (v.read _ _).mp j
    exact (v.position a k).2.1
  obtain ⟨z,g,b,N,E,I,D',W,t',h',a,c',T,l',w,o,s⟩ := r p u b' D l y _ e
  exact ⟨z,g,b,N,E,I,D',W,t',h',a,c',T,l',w,o,fun _ q k => f _ q (s _ q k)⟩

theorem has_fronts (u : t.Coded g₀) (e : P.FiniteFronts g₀ H K L) : P.HasFronts H K L := by
  obtain ⟨a,b,i,j,B,Z,O,F,G,o,x⟩ := e
  obtain ⟨Q,R,h,v,_⟩ := P.graded_states u o.root
  exact ⟨a,b,i,j,Z,O,F,G,Q,R,h,o.basic,o.small,P.open_states o v u,
    fun _ _ t' g => P.displays_of_requests v (x _ _ t' g)⟩

end Product
end Setup
end Mixed
end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end
