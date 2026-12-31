import Formalizations.CHBracket.ListedCharts
import Formalizations.CHBracket.RankEnumeration
import Formalizations.CHBracket.PackingRoot

/-!
# Reducing the signed sequence to internally listed fronts

The generators and the finite pattern data may have different
index tables. Only the two lists have to belong to the first
ultrapower. No simultaneous enumeration of its universe is assumed.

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
open Axiomatization
variable {F β : M.Domain}
open Palette Cuts.Reflection
variable {N K : M.Domain} {D X' : t.T.M₀.X.Domain}
    {Z : A.N.Domain}
open Axiomatization
variable {J : Cuts.TransitiveModel M}
open Axiomatization.Inside Cuts.Reading

variable {J₀ V₀ : A.N.Domain} {L L₀ Z₀ : M.Domain}
variable {F G O Q R h a' b' : A.N.Domain}
open Lifted.Tables Lifted.Tables.Pattern Transfer
variable {N E I D₀ W₀ F₀ Y₀ g₀ u₀ : M.Domain}
variable {n r' i' f g U' V' H' : A.N.Domain}
variable {S₀ : M.Domain → Prop}

def ListedDisplays (K : M.Domain) (Q R h Z O F G U : A.N.Domain)
    (S₀ : M.Domain → Prop) :=
  ∀ p, A.N.mem p Q → ∀ n, A.N.mem n (A.e A.P.ω) → ∀ B, P.Address Z O B →
    ∃ r, A.N.mem r B ∧ ∃ b N E I D₀ W₀, t.C.Pattern b N E I D₀ W₀ ∧ t.G b ∧
      Supported S₀ N E I D₀ W₀ ∧ P.Faces K N I D₀ W₀ Z F G r ∧
      P.Corners W₀ D₀ Z r U ∧ P.Front Q R h p n N E I D₀

theorem ListedDisplays.charts {P : t.Product} (u : P.ListedDisplays K Q R h Z O F G U S₀) :
    P.ListedCharts K Q R h Z O F G U S₀ := by
  intro p m n k B a
  obtain ⟨r,v,b,N,E,I,D,W,y,j,s,c,o,f⟩ := u _ m _ k B a
  exact ⟨r,v,b,N,E,I,D,W,y,j,s,c,o,P.packs_of_front y f⟩

def ListedFronts (H : A.N.Domain) (K L : M.Domain) :=
  ∃ a b, A.N.mem a (A.e d) ∧ A.N.mem b (A.e d) ∧
    ∃ Z O F G Q R h, A.SmallFamily Z ∧
    (∃ X J, t.T.M₁.Indexed A.length X J ∧ (∃ i, M.mem i X) ∧ A.N.MemberSubset Z (A.e X)) ∧
    Pool.States (pairing A.map.zfc) (A.e A.P.ω) (A.e A.P.X) (A.e K) (A.e L)
      P.Q (A.e t.T.first.R) Z O F G Q R h ∧
    ∀ V U, (∀ z, A.N.mem z V ↔ z = a ∨ z = b) →
      Independent.Join_d (S := A.N) P.B P.V H V U →
        ∃ P₀, t.T.M₁.Listed A.length P₀ ∧ P.ListedDisplays K Q R h Z O F G U P₀

def ListedStates (H : A.N.Domain) (K L : M.Domain) :=
  ∃ a b, A.N.mem a (A.e d) ∧ A.N.mem b (A.e d) ∧
    ∃ Z O F G Q R h, A.SmallFamily Z ∧
    (∃ X J, t.T.M₁.Indexed A.length X J ∧ (∃ i, M.mem i X) ∧ A.N.MemberSubset Z (A.e X)) ∧
    Pool.States (pairing A.map.zfc) (A.e A.P.ω) (A.e A.P.X) (A.e K) (A.e L)
      P.Q (A.e t.T.first.R) Z O F G Q R h ∧
    ∃ V U, (∀ z, A.N.mem z V ↔ z = a ∨ z = b) ∧
      Independent.Join_d (S := A.N) P.B P.V H V U ∧
        ∃ P₀, t.T.M₁.Listed A.length P₀ ∧ P.ListedCharts K Q R h Z O F G U P₀

theorem ListedFronts.states {P : t.Product} (m : P.ListedFronts H K L)
    (graph : P.Graph H) : P.ListedStates H K L := by
  obtain ⟨a,b,x,y,Z,O,F,G,Q,R,h,sm,j,s,e⟩ := m
  obtain ⟨V,v⟩ := KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l A.map.zfc)) a b
  have sub : A.N.MemberSubset V (A.e d) := by
    intro z k
    rcases (v _).mp k with rfl|rfl
    · exact x
    exact y
  obtain ⟨_,_,_,T,_,_,_,_,_,_,_,join⟩ := P.all_joins graph sub
  obtain ⟨P₀,f,g⟩ := e _ _ v join
  exact ⟨a,b,x,y,Z,O,F,G,Q,R,h,sm,j,s,V,T,v,join,P₀,f,g.charts⟩

theorem signed_of_listed (cl : t.Ranked)
    (test : Last.Base (pairing A.map.zfc) (A.e A.P.ω) (A.e A.P.X) (A.e K) (A.e L))
    (graph : P.Graph H) (m : P.ListedStates H K L) : A.Signed K L c (A.e d) := by
  obtain ⟨a,b,x,y,Z,O,F,G,Q,R,h,sm,⟨X,J,j,ne,i⟩,s,V,T,v,join,P₀,f,g⟩ := m
  obtain ⟨_,_,_,w⟩ := P.indexed_name cl j ne i sm
  obtain ⟨Y,u,r⟩ := P.generators_of_name w
  obtain ⟨U,D,o⟩ := P.decode cl graph u r
  have sub : A.N.MemberSubset V (A.e d) := by
    intro z k
    rcases (v _).mp k with rfl|rfl
    · exact x
    exact y
  obtain ⟨Y₀,_,_,T',l,rfl,_,_,_,sum,tr,other⟩ := P.all_joins graph sub
  obtain rfl : T' = T := A.map.zfc.1.eq_of_same_members _ _ fun p => (other p).trans (join p).symm
  exact o.signed test x y l (fun _ k => (v _).mp (A.mem_iff.mpr k)) sum tr s f g

end Product
end Setup
end Mixed
end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end
