import Formalizations.CHBracket.GradedFocus
import Formalizations.CHBracket.RegisterCover

/-!
# Preliminary states in the mixed tail

The restricted board contains an initial state for every seed
and every legal strengthening of a state on the board.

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
variable {C₁ A₀ U₀ V₀ B₀ T₀ a₀ b₀ j₀ t₀ v₀ : M.Domain}
variable {r' s' t' v' x' y' : A.N.Domain}
open Cuts.Arrays Cuts.Arrays.Selection Cuts.Arrays.Testing
variable {Y' Z' Q' h' : A.N.Domain}

abbrev Covered (g₀ : t.GradingData) (K L : M.Domain) (H p a b Z O F G : A.N.Domain) :=
  Testing.Cover P.system g₀.actual (A.e A.P.X) (A.e K) (A.e L) H p a b Z O F G

abbrev Focused (Z O Q R h Q' h' : A.N.Domain) :=
  Pool.Focus (pairing A.map.zfc) (A.e A.P.ω) (A.e A.P.X) P.Q (A.e t.T.first.R) Z O Q R h Q' h'

theorem focus (u : t.Coded g₀) (m : A.N.mem B P.Q) (Z O : A.N.Domain) :
    ∃ Q R h Q' h', P.system.Board g₀.actual B Q R h ∧ P.Focused Z O Q R h Q' h' := by
  obtain ⟨Q,R,h,v,g⟩ := P.graded_states u m
  have pos : Poset_d (S := A.N) P.Q (A.e t.T.first.R) :=
    ⟨fun _ l => t.successorOrder.refl (P.system.has l),
      fun _ l _ k _ n => t.successorOrder.trans (P.system.has l) (P.system.has k) (P.system.has n),
      fun _ l _ k => t.successorOrder.anti (P.system.has l) (P.system.has k)⟩
  obtain ⟨Q',h',f⟩ := Pool.focus A.map.zfc A.map.nat pos g v.map
    (fun x y => v.mono x y) (A.e A.P.X) Z O
  exact ⟨Q,R,h,Q',h',v,f⟩

theorem focus_states (o : P.Covered g₀ K L H B a' b' Z O F G)
    (v : P.system.Board g₀.actual B Q R h) (f : P.Focused Z O Q R h Q' h') :
    Pool.States (pairing A.map.zfc) (A.e A.P.ω) (A.e A.P.X) (A.e K) (A.e L)
      P.Q (A.e t.T.first.R) Z O F G Q' R h' := by
  refine ⟨f.graded,f.map,fun _ _ _ _ x y =>
    v.mono ((f.read _ _).mp x).2 ((f.read _ _).mp y).2,f.preliminary,?_,o.separate⟩
  intro U hu
  obtain ⟨q,hq,qb,pre,r,hr,j,z⟩ := o.seeds _ hu
  obtain ⟨x,_,k⟩ := v.start hq (P.system.actual hq qb)
  have m := f.enter _ _ k pre
  exact ⟨x,m,q,hq,(f.read _ _).mpr ⟨m,k⟩,r,hr,j,z⟩

end Product
end Setup
end Mixed
end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end
