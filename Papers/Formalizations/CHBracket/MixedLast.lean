import Formalizations.CHBracket.LastCut
import Formalizations.CHBracket.MixedContinuum
import Formalizations.CHBracket.LastSelection
import Formalizations.CHBracket.LastPerfect

/-!
# Turning the signed sequence into the required set of vertices

Haoxuan Ye

The ground-test assertion is used only in bounded initial extensions.
Only the signs and the pullback of the allowed pairs must be captured.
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
open Axiomatization Axiomatization.Inside
variable {X Y F γ i B R : M.Domain} {Z W : A.N.Domain}
open Last
variable {K L : M.Domain} {c d a b f g y : A.N.Domain}

def GroundTests (L : M.Domain) :=
  ∀ {i} (t : A.Stage i) (P : t.SacksStep),
    Tests_d (pairing t.map.zfc) (t.e A.P.ω) P.Q P.V (t.e L)

def Signed (K L : M.Domain) (c d : A.N.Domain) :=
  ∃ a b, A.N.mem a d ∧ A.N.mem b d ∧ ∃ y f g,
    A.N.IsSetInjectionFromTo (pairing A.map.zfc) y (A.e A.P.X) (A.e A.length) ∧
    Repeats_d (S := A.N) (A.e A.P.X) (A.e K) (A.e L) f g ∧
    Consistent_d (S := A.N) (A.e A.P.X) (A.e K) f g ∧
    ∀ i j, A.N.mem i (A.e A.P.X) → A.N.mem j (A.e A.P.X) → i ≠ j →
      Opposite_d (S := A.N) (A.e K) f g i j ∨ Allowed (pairing A.map.zfc) y c a b i j

theorem select (m : SmallSet_d (pairing A.P.z) A.length K)
    (u : A.GroundTests L) (h : A.Signed K L c d) :
    Thin_d (pairing A.map.zfc) d (A.e A.P.X) (A.e A.length) c := by
  obtain ⟨a,b,h,k,y,f,g,j,v,s,l⟩ := h
  obtain ⟨W,r,w⟩ := A.early_link y c a b
  have d' : Data_d (S := A.N) (A.e A.P.X) (A.e K) (A.e L) f g W := by
    refine ⟨v,s,fun i i' z z' e => ?_⟩
    exact (l i z i' z' e).imp_right (fun x => (r.2 _ _).mpr ⟨i',z',x⟩)
  obtain ⟨F,G,p,q,n⟩ := A.trim m d'
  obtain ⟨i,t,⟨x,rfl⟩,⟨z,rfl⟩,⟨b',rfl⟩,⟨P⟩⟩ := A.three_sacks p q w
  exact P.thin j h k r (perfect t.map.zfc t.map.nat P.trees (u t P)
    ((t.data_iff _ _ _ _ _ _).mpr n))

theorem signed_colors (m : SmallSet_d (pairing A.P.z) A.length K)
    (u : A.GroundTests L)
    (g : ∀ d, A.N.mem d (A.e A.P.ω) → (∃ a, A.N.mem a d) →
      ∀ c, Paint_d (pairing A.map.zfc) d (A.e A.length) c → A.Signed K L c d) :
    A.Colors :=
  fun d h z c v => A.select m u (g d h z c v)

end Mixed
end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end
