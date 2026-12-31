import Formalizations.CHBracket.MixedTailBoard
import Formalizations.CHBracket.PoolStates
import Formalizations.CHBracket.PackingFinite

/-!
# Reducing the state-space requirements to one anchor

It suffices to make the open labels dense below the anchor and supply a
representative for each test set. Arbitrary graded extensions then lift to
finite requests at ground conditions.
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

structure OpenData (K L : M.Domain) (B Z O F G : A.N.Domain) : Prop where
  root : A.N.mem B P.Q
  basic : Basic_d (S := A.N) (A.e A.length) P.Q Z
  small : A.SmallFamily Z
  dense : Pool.Preliminary_d (S := A.N) (A.e A.P.X) P.Q (A.e t.T.first.R) Z O B
  seeds : ∀ U, A.N.mem U (A.e L) → ∃ p, A.N.mem p P.Q ∧ P.system.Le p B ∧
    ∃ r, A.N.mem r (A.e A.P.X) ∧ InOpen_d (S := A.N) P.Q (A.e t.T.first.R) Z r p ∧
      Pool.Restriction (A.e A.P.X) (A.e K) P.Q (A.e t.T.first.R) Z F G r U
  separate : Pool.Separated (A.e A.P.X) (A.e K) P.Q (A.e t.T.first.R) Z F G

theorem open_below (o : P.OpenData K L B Z O F G) (m : A.N.mem p P.Q) (l : P.system.Le p B) :
    Pool.Preliminary_d (S := A.N) (A.e A.P.X) P.Q (A.e t.T.first.R) Z O p := by
  intro u v q a d'
  obtain ⟨r,b',rq,rb⟩ := P.system.refines o.root m l q a d'
  obtain ⟨y,y',yr,t'⟩ := o.dense _ v _ b' rb
  exact ⟨_,y',t.successorOrder.trans (P.system.has y') (P.system.has b') (P.system.has a) yr rq,t'⟩

theorem open_states (o : P.OpenData K L B Z O F G)
    (v : P.system.Board g₀.actual B Q R h) (u : t.Coded g₀) :
    Pool.States (pairing A.map.zfc) (A.e A.P.ω) (A.e A.P.X) (A.e K) (A.e L)
      P.Q (A.e t.T.first.R) Z O F G Q R h := by
  refine ⟨v.graded (P.quotient_fusion u),v.map,fun _ _ _ _ => v.mono,?_,?_,o.separate⟩
  · intro x p e
    obtain ⟨m,_,c'⟩ := (v.read _ _).mp e
    have l := v.position m c'
    exact P.open_below o l.1 l.2.1
  intro U m
  obtain ⟨p,a,l,r,y,k,e⟩ := o.seeds _ m
  obtain ⟨x,v',z⟩ := v.start a l
  exact ⟨x,v',p,a,z,r,y,k,e⟩

end Product
end Setup
end Mixed
end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end
