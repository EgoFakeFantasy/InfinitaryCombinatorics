import Formalizations.CHBracket.PackingRoot
import Formalizations.CHBracket.PoolCharts

/-!
# From two-color rectangles and protected fronts to the one-vertex lemma

Haoxuan Ye

The front data in this file concern the quotient product and local
gluing. They do not involve the choice of any actual vertex or the
value of the edge name at that vertex.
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

def Displays (K : M.Domain) (Q R h Z O F G U : A.N.Domain) :=
  ∀ p, A.N.mem p Q → ∀ n, A.N.mem n (A.e A.P.ω) → ∀ B, P.Address Z O B →
    ∃ r, A.N.mem r B ∧ ∃ b N E I D₀ W₀, t.C.Pattern b N E I D₀ W₀ ∧ t.G b ∧
      P.Faces K N I D₀ W₀ Z F G r ∧ P.Corners W₀ D₀ Z r U ∧ P.Front Q R h p n N E I D₀

theorem charts_of_displays (l : P.Displays K Q R h Z O F G U) : P.Charts K Q R h Z O F G U := by
  intro p m n k B a
  obtain ⟨r,v,b,N,E,I,D,W,u,j,c,o,f⟩ := l _ m _ k B a
  exact ⟨r,v,b,N,E,I,D,W,u,j,c,o,P.packs_of_front u f⟩

def HasFronts (H : A.N.Domain) (K L : M.Domain) :=
  ∃ a b, A.N.mem a (A.e d) ∧ A.N.mem b (A.e d) ∧
    ∃ Z O F G Q R h, Basic_d (S := A.N) (A.e A.length) P.Q Z ∧ A.SmallFamily Z ∧
    Pool.States (pairing A.map.zfc) (A.e A.P.ω) (A.e A.P.X) (A.e K) (A.e L)
      P.Q (A.e t.T.first.R) Z O F G Q R h ∧
    ∀ V U, (∀ z, A.N.mem z V ↔ z = a ∨ z = b) →
      Independent.Join_d (S := A.N) P.B P.V H V U → P.Displays K Q R h Z O F G U

theorem charts_of_fronts (graph : P.Graph H) (m : P.HasFronts H K L) : P.HasCharts H K L := by
  obtain ⟨a,b,x,y,Z,O,F,G,Q,R,h,r,z,s,l⟩ := m
  obtain ⟨V,v⟩ := KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l A.map.zfc)) a b
  have sub : A.N.MemberSubset V (A.e d) := by
    intro i n
    rcases (v _).mp n with rfl|rfl
    · exact x
    exact y
  obtain ⟨_,_,_,U,_,_,_,_,_,_,_,sum⟩ := P.all_joins graph sub
  exact ⟨a,b,x,y,Z,O,F,G,Q,R,h,V,U,r,z,s,v,sum,P.charts_of_displays (l _ _ v sum)⟩

theorem signed_of_fronts (cl : t.Closed)
    (base : Last.Base (pairing A.map.zfc) (A.e A.P.ω) (A.e A.P.X) (A.e K) (A.e L))
    (graph : P.Graph H) (m : P.HasFronts H K L) : A.Signed K L c (A.e d) :=
  t.signed_of_pools cl base
    (P.pools_of_states cl graph base (P.states_of_charts cl (P.charts_of_fronts graph m)))

end Product
end Setup
end Mixed

def FrontSelection :=
  ∀ {M : Structure.{1}} (A : Mixed M), A.Strong →
    ∀ K L, Last.Base (pairing A.map.zfc) (A.e A.P.ω) (A.e A.P.X) (A.e K) (A.e L) →
    ∃ X, Light_d (pairing A.P.z) A.length X ∧
      ∀ {d c} (t : A.Setup d c), M.mem X t.T.W.U → t.Closed →
        ∀ (P : t.Product) {H}, P.Complete H → P.HasFronts H K L

theorem states_of_front_selection (u : FrontSelection) : StateSelection := by
  intro M A s K L b
  obtain ⟨X,l,r⟩ := u A s K L b
  exact ⟨X,l,fun t x h P _ v =>
    P.states_of_charts h (P.charts_of_fronts v.1.1.1 (r t x h P v.1.1))⟩

theorem derive_fronts (u : FrontSelection) : Derives strongTheory (forceable noGoal) :=
  derive_states (states_of_front_selection u)

theorem via_fronts (u : FrontSelection) (h : Consistent strongTheory) : Separation :=
  via_states (states_of_front_selection u) h

end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end
