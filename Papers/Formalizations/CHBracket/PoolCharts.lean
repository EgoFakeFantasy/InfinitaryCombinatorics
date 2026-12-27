import Formalizations.CHBracket.PoolPacking

/-!
# The one-vertex lemma via finite transfer on a neighborhood of each address

Only the two-color join on the product is used in specifying the
neighborhoods. Neither an actual vertex nor any of its edge colors are
parameters of the covering property.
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

def Address (Z O B : A.N.Domain) :=
  A.N.MemberSubset B (A.e A.P.X) ∧
    (∀ r, A.N.mem r B → ∀ s, A.N.mem s B →
      Together_d (S := A.N) P.Q (A.e t.T.first.R) Z r s) ∧
    ∀ u, A.N.mem u (A.e A.P.X) → ∃ r, A.N.mem r B ∧ Rd_entry_d u r O

def Charts (K : M.Domain) (Q R h Z O F G U : A.N.Domain) :=
  ∀ p, A.N.mem p Q → ∀ n, A.N.mem n (A.e A.P.ω) →
    ∀ B, P.Address Z O B → ∃ r, A.N.mem r B ∧ P.Plan K Q R h Z F G p n r U

theorem address (lab : Pool.Labels (A.e A.P.X) (A.e A.length) (A.e K) P.Q
      (A.e t.T.first.R) Z J O H' F G f g)
    (m : A.N.mem i' H') :
    ∃ B, P.Address Z O B ∧ ∀ r, A.N.mem r B → Rd_entry_d i' r J := by
  let X := A.e A.P.X
  have z := ZFC.models_zf_l A.map.zfc
  obtainₛ B, b := ⟪r ∈ X | rd_entry0_sat_l(i',r,J)⟫
  obtain ⟨_,_,u,v⟩ := (lab.valid _).mp m
  refine ⟨B,⟨fun _ y => ((b _).mp y).1,?_,?_⟩,fun _ y => ((b _).mp y).2⟩
  · intro r y s x
    obtain ⟨r',j⟩ := (b _).mp y
    obtain ⟨s',k⟩ := (b _).mp x
    exact u r r' s s' j k
  intro t m
  obtain ⟨r,l,a,g⟩ := v _ m
  exact ⟨r,(b _).mpr ⟨l,g⟩,a⟩

theorem step_of_charts (cl : t.Closed)
    (lab : Pool.Labels (A.e A.P.X) (A.e A.length) (A.e K) P.Q
      (A.e t.T.first.R) Z J O H' F G f g) (col : P.OpenColumns H Z J)
    (palette : A.N.MemberSubset V (A.e d))
    (two : ∀ z, A.N.mem z V → z = a' ∨ z = b')
    (sum : Independent.Join_d (S := A.N) P.B P.V H V U)
    (c' : P.Charts K Q R h Z O F G U) :
    Pool.Step (A.e A.P.ω) (A.e A.P.X) (A.e A.length) (A.e t.T.W.D) P.Q
      (A.e t.T.first.R) Z (A.e d) (A.e t.table.first) (A.e K) f g F G a' b' H' Q R h := by
  apply Pool.one_from_local A.map.zfc A.map.first.1 (t.large_sets cl) J
  intro p m n z i v
  obtain ⟨B,y,u⟩ := P.address lab v
  obtain ⟨r,l,o⟩ := c' p m n z B y
  exact ⟨r,y.1 _ l,u _ l,P.local_answer lab col palette two sum (y.1 _ l) o⟩

def HasCharts (H : A.N.Domain) (K L : M.Domain) :=
  ∃ a b, A.N.mem a (A.e d) ∧ A.N.mem b (A.e d) ∧
    ∃ Z O F G Q R h V U, Basic_d (S := A.N) (A.e A.length) P.Q Z ∧ A.SmallFamily Z ∧
    Pool.States (pairing A.map.zfc) (A.e A.P.ω) (A.e A.P.X) (A.e K) (A.e L)
      P.Q (A.e t.T.first.R) Z O F G Q R h ∧
    (∀ z, A.N.mem z V ↔ z = a ∨ z = b) ∧
    Independent.Join_d (S := A.N) P.B P.V H V U ∧ P.Charts K Q R h Z O F G U

theorem states_of_charts (cl : t.Closed) (s : P.HasCharts H K L) : P.HasStates H K L := by
  obtain ⟨a,b,x,y,Z,O,F,G,Q,R,h,V,U,r,z,m,i,j,e⟩ := s
  have sub : A.N.MemberSubset V (A.e d) := by
    intro c t'
    rcases (i _).mp t' with rfl | rfl
    · exact x
    exact y
  exact ⟨a,b,x,y,Z,O,F,G,Q,R,h,r,z,m,fun _ col _ _ _ lab =>
    P.step_of_charts cl lab col sub (fun _ => (i _).mp) j e⟩

end Product
end Setup
end Mixed
end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end
