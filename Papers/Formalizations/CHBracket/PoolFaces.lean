import Formalizations.CHBracket.PoolLanding
import Formalizations.CHBracket.MixedStates

/-!
# Reading the terminal cases of a transfer pattern

A mismatched sign permits any color. All other terminal nodes use
the common two-color join in the product partition.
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
open Axiomatization Palette Cuts.Reflection Cuts.Reading
variable {D : t.T.M₀.X.Domain} {Z J : A.N.Domain}
variable {K L : M.Domain}
variable {F G O Q R h a' b' : A.N.Domain}
open Lifted.Tables.Pattern Transfer
variable {N E I D₀ W₀ F₀ Y₀ g₀ u₀ : M.Domain}
variable {n r' i' f g U' V' H' : A.N.Domain}

def Faces (K N I D₀ W₀ : M.Domain) (Z F G r' : A.N.Domain) :=
  ∀ x s, M.mem x N → Rd_entry_d x t.T.κ₁ I → Rd_entry_d x s D₀ →
    ∃ v, A.N.mem v (A.e A.P.X) ∧
      InOpen_d (S := A.N) P.Q (A.e t.T.first.R) Z v (A.e s) ∧
      (M.mem x W₀ ∨ Last.Opposite_d (S := A.N) (A.e K) F G r' v)

def Corners (W₀ D₀ : M.Domain) (Z r' U : A.N.Domain) :=
  ∀ x s, M.mem x W₀ → Rd_entry_d x s D₀ →
    Cuts.Reading.Rectangle_d (S := A.N) P.Q (A.e t.T.first.R) Z r' (A.e s) U

theorem conflict (lab : Pool.Labels (A.e A.P.X) (A.e A.length) (A.e K) P.Q
      (A.e t.T.first.R) Z J O H' F G f g)
    (m : A.N.mem i' (A.e A.length)) (l : A.N.mem r' (A.e A.P.X)) (mark : Rd_entry_d i' r' J)
    (o : Last.Opposite_d (S := A.N) (A.e K) F G r' V') (e : A.N.Domain) :
    Pool.Permit_d (S := A.N) (A.e K) f g F G a' b' i' V' e := by
  obtain ⟨k,t,h⟩ := o
  exact .inl ⟨k,t,h.imp (And.imp_left (fun a => (lab.yes.2 _ _).mpr ⟨m,t,r',l,mark,a⟩))
    (And.imp_left (fun a => (lab.no.2 _ _).mpr ⟨m,t,r',l,mark,a⟩))⟩

theorem face_answer (lab : Pool.Labels (A.e A.P.X) (A.e A.length) (A.e K) P.Q
      (A.e t.T.first.R) Z J O H' F G f g)
    (colors : M.MemberSubset Y₀ d) (two : ∀ z, M.mem z Y₀ → A.e z = a' ∨ A.e z = b')
    (m : M.mem i A.length) (l : A.N.mem r' (A.e A.P.X)) (mark : Rd_entry_d (A.e i) r' J)
    (e : P.Faces K N I D₀ W₀ Z F G r')
    (a : P.L.Tail t.G x)
    (u : Terminal_d (S := M) t.T.κ₁ t.T.first.B t.T.first.R t.table.first
      A.length Y₀ N I D₀ W₀ i x) :
    ∃ y, A.N.mem y P.Q ∧ Rd_entry_d y (A.e x) (A.e t.T.first.R) ∧
      ∃ v, A.N.mem v (A.e A.P.X) ∧ ∃ k, A.N.mem k (A.e d) ∧
        Pool.Permit_d (S := A.N) (A.e K) f g F G a' b' (A.e i) v k ∧
        InOpen_d (S := A.N) P.Q (A.e t.T.first.R) Z v y ∧
        ColourAt_d (S := A.N) P.Q (A.e t.T.first.R) (A.e t.table.first) (A.e i) (A.e A.length) k y := by
  obtain ⟨j,k,s,b,c',z,y,h⟩ := u
  obtain ⟨v,w,g',n⟩ := e _ _ k c' z
  have p := P.sq.factors
  have a'₀ := P.tail.read.mpr a
  have v' := Pool.keep_open p (P.tail.read.mpr (P.L.one.upward t.gen a b y)) a'₀
    (A.entry_iff.mp y) g'
  rcases n with n | n
  · obtain ⟨q,d',f',r,e',u'⟩ := P.actual_shade a (h n)
    have q' := P.tail.read.mpr d'
    have l' := A.entry_iff.mp f'
    exact ⟨_,q',l',v,w,_,A.mem_iff.mpr (colors _ e'),.inr (two _ e'),
      Pool.keep_open p a'₀ q' l' v',_,q',p.1 _ q',A.cell_iff.mp u'⟩
  obtain ⟨q,d',f',r,e',u'⟩ := P.actual_colours _ (A.mem_iff.mpr m) _ a'₀
  exact ⟨q,d',f',v,w,r,e',P.conflict lab (A.mem_iff.mpr m) l mark n r,
    Pool.keep_open p a'₀ d' f' v',u'⟩

end Product
end Setup
end Mixed
end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end
