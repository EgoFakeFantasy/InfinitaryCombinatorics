import Formalizations.CHBracket.PoolFaces
import Formalizations.CHBracket.PoolLocal

/-!
# Using a common protected refinement of terminal conditions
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

def Packs (Q R h p n : A.N.Domain) (N E I D₀ W₀ : M.Domain) :=
  ∀ i Y₀ u₀ F₀, M.mem i A.length → M.MemberSubset Y₀ d → t.G u₀ →
    Cert_d (S := M) t.T.κ₁ t.T.first.B t.T.first.R t.T.first.L A.length t.table.first
      Y₀ N E I D₀ W₀ i u₀ F₀ →
      ∃ q, A.N.mem q Q ∧ Pool.Triple_d (S := A.N) R n q p ∧
      ∃ s, P.L.Tail t.G s ∧ Rd_entry_d q (A.e s) h ∧
        Lands_d (S := M) t.T.κ₁ t.T.first.B t.T.first.R t.table.first
          A.length Y₀ N I D₀ W₀ i s

def Plan (K : M.Domain) (Q R h Z F G p n r' U : A.N.Domain) :=
  ∃ b N E I D₀ W₀, t.C.Pattern b N E I D₀ W₀ ∧ t.G b ∧
    P.Faces K N I D₀ W₀ Z F G r' ∧ P.Corners W₀ D₀ Z r' U ∧ P.Packs Q R h p n N E I D₀ W₀

theorem packed_answer (lab : Pool.Labels (A.e A.P.X) (A.e A.length) (A.e K) P.Q
      (A.e t.T.first.R) Z J O H' F G f g)
    (colors : M.MemberSubset Y₀ d) (two : ∀ z, M.mem z Y₀ → A.e z = a' ∨ A.e z = b')
    (m : M.mem i A.length) (l : A.N.mem r' (A.e A.P.X)) (mark : Rd_entry_d (A.e i) r' J)
    (e : P.Faces K N I D₀ W₀ Z F G r')
    (pack : P.Packs Q R h p n N E I D₀ W₀)
    (z : Returned t.T t.table t.G Y₀ N E I D₀ W₀ i) :
    ∃ q, A.N.mem q Q ∧ Pool.Triple_d (S := A.N) R n q p ∧
      Pool.Won_d (S := A.N) (A.e A.P.X) (A.e A.length) P.Q (A.e t.T.first.R) Z
        (A.e d) (A.e t.table.first) (A.e K) f g F G a' b' h (A.e i) q := by
  obtain ⟨F₀,_,_,⟨u,g',ok⟩,_⟩ := z
  obtain ⟨q,j,b,s,v,y,o⟩ := pack _ _ _ _ m colors g' ok
  refine ⟨q,j,b,_,P.tail.read.mpr v,y,?_⟩
  intro x k r
  obtain ⟨x,a,rfl⟩ := (P.tail _).mp k
  obtain ⟨y,c',d',z'⟩ := P.terminal (P.L.one.has v) o a (A.entry_iff.mpr r)
  obtain ⟨q',q'',a,b'⟩ := P.face_answer lab colors two m l mark e c' z'
  exact ⟨q',q'',P.sq.factors.2.1 _ q'' _ (P.tail.read.mpr c') _ k a (A.entry_iff.mp d'),b'⟩

theorem local_answer (lab : Pool.Labels (A.e A.P.X) (A.e A.length) (A.e K) P.Q
      (A.e t.T.first.R) Z J O H' F G f g) (col : P.OpenColumns H Z J)
    (palette : A.N.MemberSubset V (A.e d))
    (two : ∀ z, A.N.mem z V → z = a' ∨ z = b')
    (sum : Independent.Join_d (S := A.N) P.B P.V H V U)
    (l : A.N.mem r' (A.e A.P.X))
    (plan : P.Plan K Q R h Z F G p n r' U) :
    ∃ W, A.N.mem W (A.e t.T.W.D) ∧
      Pool.Local_d (S := A.N) (A.e A.P.X) (A.e A.length) P.Q (A.e t.T.first.R) Z
        (A.e d) (A.e t.table.first) (A.e K) f g F G a' b' H' Q R h p n J r' W := by
  obtain ⟨r,m,rfl⟩ := (A.map.full _ _).mp l
  have k := t.T.W.ord.transitive _ (A.P.first_lt A.ready.2.1) _ m
  obtain ⟨X,B,_,b,over,use⟩ := col.2 _ k
  obtain ⟨Y₀,colors,rfl,e⟩ := use _ _ palette sum
  obtain ⟨b₀,N,E,I,D₀,W₀,o,g',faces,corner,pack⟩ := plan
  obtain ⟨Y,y,s,run⟩ := e.1 _ _ _ _ _ _ o g' (fun x z h q => over _ _ (corner _ _ h q))
  refine ⟨_,A.mem_iff.mpr y,?_⟩
  intro i v _ h'
  obtain ⟨i,w,rfl⟩ := (A.map.full _ _).mp v
  exact P.packed_answer lab colors (fun _ a => two _ (A.mem_iff.mpr a))
    (s _ w) l h' faces pack (run _ w ((b _ (A.mem_iff.mpr (s _ w))).mpr h'))

end Product
end Setup
end Mixed
end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end
