import Formalizations.CHBracket.PoolStates
import Formalizations.CHBracket.MixedPools

/-!
# Applying the open-test reflection theorem to the signed recursion

Haoxuan Ye

The order and the color relation here are those of the quotient of
the lifted iteration. The proof obtains all the reflection inputs
from that quotient and the measure.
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

theorem actual_colours :
    Pool.Colours (S := A.N) (A.e A.length) P.Q (A.e t.T.first.R) (A.e d) (A.e t.table.first) := by
  intro i m p l
  obtain ⟨i',u,rfl⟩ := (A.map.full _ _).mp m
  obtain ⟨p',v,rfl⟩ := (P.tail _).mp l
  have Z := ZFC.models_zf_l A.P.z
  let B := t.T.first.B
  let C := t.table.first
  let k := A.length
  obtainₛ X, y := ⟪q ∈ B | ∃ a ∈ d, Palette.cell_sat_l(C,i',k,a,q)⟫
  have part := (t.table.valid₁ _ (t.T.first.ord.transitive _ t.T.move _ u) _ t.T.move).1
  obtain ⟨q,z,b,e⟩ := P.L.one.survives A.P.z t.gen (X := X) v (by
    intro q h _
    obtain ⟨r,m,n,s⟩ := part.2.2 _ h
    exact ⟨r,m,n,(y _).mpr ⟨m,s⟩⟩)
  obtain ⟨r,a,n,f⟩ := (y _).mp e
  have j := P.tail.read.mpr z
  exact ⟨_,j,A.entry_iff.mp b,_,A.mem_iff.mpr n,_,j,A.entry_iff.mp (t.T.first.refl r),
    A.cell_iff.mp f⟩

theorem reflection_data (cl : t.Closed) (o : P.OpenColumns H Z J)
    (s : Separates_d (S := A.N) (A.e A.length) (A.e t.T.W.D) P.Q (A.e t.T.first.R) Z J) :
    Pool.ReflectionData (pairing A.map.zfc) (A.e A.P.ω) (A.e A.P.X) (A.e A.length)
      (A.e t.T.W.D) P.Q (A.e t.T.first.R) Z J (A.e d) (A.e t.table.first) c :=
  ⟨A.map.nat,A.map.first,A.regular,A.mem_iff.mpr (A.P.first_lt A.ready.2.1),t.large_sets cl,
    P.sq.factors,P.actual_colours,s,o.1⟩

def HasStates (H : A.N.Domain) (K L : M.Domain) :=
  ∃ a b, A.N.mem a (A.e d) ∧ A.N.mem b (A.e d) ∧
    ∃ Z O F G Q R h, Basic_d (S := A.N) (A.e A.length) P.Q Z ∧ A.SmallFamily Z ∧
    Pool.States (pairing A.map.zfc) (A.e A.P.ω) (A.e A.P.X) (A.e K) (A.e L)
      P.Q (A.e t.T.first.R) Z O F G Q R h ∧
    ∀ J, P.OpenColumns H Z J → ∀ U f g,
      Pool.Labels (A.e A.P.X) (A.e A.length) (A.e K) P.Q (A.e t.T.first.R) Z J O U F G f g →
        Pool.Step (A.e A.P.ω) (A.e A.P.X) (A.e A.length) (A.e t.T.W.D) P.Q
          (A.e t.T.first.R) Z (A.e d) (A.e t.table.first) (A.e K) f g F G a b U Q R h

theorem pools_of_states (cl : t.Closed) (graph : P.Graph H)
    (base : Last.Base (pairing A.map.zfc) (A.e A.P.ω) (A.e A.P.X) (A.e K) (A.e L))
    (p : P.HasStates H K L) : t.HasPools K L := by
  obtain ⟨a,b,u,v,Z,O,F,G,Q,R,h,w,y,s,step⟩ := p
  obtain ⟨J,o,e⟩ := P.separated_columns cl graph w y
  obtain ⟨U,f,g,l⟩ := Pool.labels A.map.zfc (A.e A.P.X) (A.e A.length) (A.e K)
    P.Q (A.e t.T.first.R) Z J O F G
  obtain ⟨Y,B,t⟩ := Pool.realize A.map.zfc (P.reflection_data cl o e) base.size l s
    (step J o U f g l)
  exact ⟨a,b,u,v,Q,R,Y,B,U,f,g,t⟩

end Product
end Setup
end Mixed

def StateSelection :=
  ∀ {M : Structure.{1}} (A : Mixed M), A.Strong →
    ∀ K L, Last.Base (pairing A.map.zfc) (A.e A.P.ω) (A.e A.P.X) (A.e K) (A.e L) →
    ∃ X, Light_d (pairing A.P.z) A.length X ∧
      ∀ {d c} (t : A.Setup d c), M.mem X t.T.W.U → t.Closed →
        ∀ (P : t.Product) {H}, P.Readings H → P.HasStates H K L

theorem pools_of_state_selection (u : StateSelection) : PoolSelection := by
  intro M A s K L b
  obtain ⟨X,l,r⟩ := u A s K L b
  exact ⟨X,l,fun t x h P _ v => P.pools_of_states h v.1.1.1 b (r t x h P v)⟩

theorem derive_states (u : StateSelection) : Derives strongTheory (forceable noGoal) :=
  derive_pools (pools_of_state_selection u)

theorem via_states (u : StateSelection) (h : Consistent strongTheory) : Separation :=
  via_pools (pools_of_state_selection u) h

end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end
