import Formalizations.CHBracket.DiagonalReplies
import Formalizations.CHBracket.PoolCharts

/-!
# Realizing a family of charts covered by a single internal list

There is no closure hypothesis on the entire source. The fixed
column table supplies two diagonals. Their intersection works for
the recursion at every state and every grade.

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

def ListedPlan (K : M.Domain) (Q R h Z F G p n r' U : A.N.Domain)
    (S₀ : M.Domain → Prop) :=
  ∃ b N E I D₀ W₀, t.C.Pattern b N E I D₀ W₀ ∧ t.G b ∧ Supported S₀ N E I D₀ W₀ ∧
    P.Faces K N I D₀ W₀ Z F G r' ∧ P.Corners W₀ D₀ Z r' U ∧ P.Packs Q R h p n N E I D₀ W₀

def ListedCharts (K : M.Domain) (Q R h Z O F G U : A.N.Domain)
    (S₀ : M.Domain → Prop) :=
  ∀ p, A.N.mem p Q → ∀ n, A.N.mem n (A.e A.P.ω) →
    ∀ B, P.Address Z O B → ∃ r, A.N.mem r B ∧ P.ListedPlan K Q R h Z F G p n r U S₀

namespace Decoded
variable {P : t.Product} (o : P.Decoded H Z J₀ Y D)
    (pal : M.MemberSubset Y₀ d) (two : ∀ x, M.mem x Y₀ → A.e x = a' ∨ A.e x = b')
    (sum : t.C.source.Sum t.H Y₀ F₀) (tr : P.Trace F₀ U)
    (base : t.BaseAt L V₀) (sub : M.MemberSubset L L₀)
    (good : Certified t.table D t.C Y₀ S₀ L₀)
    (lab : Pool.Labels (A.e A.P.X) (A.e A.length) (A.e K) P.Q
      (A.e t.T.first.R) Z J₀ O H' F G f g)

include o pal two sum tr base sub good lab

theorem reply (l : A.N.mem r' (A.e A.P.X)) (plan : P.ListedPlan K Q R h Z F G p n r' U S₀) :
    ∃ W, A.N.mem W V₀ ∧
      Pool.Local_d (S := A.N) (A.e A.P.X) (A.e A.length) P.Q (A.e t.T.first.R) Z
        (A.e d) (A.e t.table.first) (A.e K) f g F G a' b' H' Q R h p n J₀ r' W := by
  obtain ⟨r,m,rfl⟩ := (A.map.full _ _).mp l
  have k := t.T.W.ord.transitive _ (A.P.first_lt A.ready.2.1) _ m
  obtain ⟨b,N,E,I,D₀,W₀,u,a,s,faces,cor,pack⟩ := plan
  obtain ⟨B,y,e,run⟩ := o.answers pal sum tr base sub good k u a s cor
  refine ⟨_,e,?_⟩
  intro i v _ h'
  obtain ⟨i,w,rfl⟩ := (A.map.full _ _).mp v
  exact P.packed_answer lab pal two ((t.T.W.internal _ y).2 _ w) l h' faces pack (run _ w h')

theorem step (c' : P.ListedCharts K Q R h Z O F G U S₀) :
    Pool.Step (A.e A.P.ω) (A.e A.P.X) (A.e A.length) V₀ P.Q
      (A.e t.T.first.R) Z (A.e d) (A.e t.table.first) (A.e K) f g F G a' b' H' Q R h := by
  apply Pool.one_from_local A.map.zfc A.map.first.1 base.large J₀
  intro p m n z i v
  obtain ⟨B,y,u⟩ := P.address lab v
  obtain ⟨r,l,e⟩ := c' p m n z B y
  exact ⟨r,y.1 _ l,u _ l,o.reply pal two sum tr base sub good lab (y.1 _ l) e⟩

end Decoded


theorem Decoded.signed {P : t.Product} (o : P.Decoded H Z J₀ Y D)
    (test : Last.Base (pairing A.map.zfc) (A.e A.P.ω) (A.e A.P.X) (A.e K) (A.e Z₀))
    (ma : A.N.mem a' (A.e d)) (mb : A.N.mem b' (A.e d))
    (pal : M.MemberSubset Y₀ d) (two : ∀ x, M.mem x Y₀ → A.e x = a' ∨ A.e x = b')
    (sum : t.C.source.Sum t.H Y₀ F₀) (tr : P.Trace F₀ U)
    (s : Pool.States (pairing A.map.zfc) (A.e A.P.ω) (A.e A.P.X) (A.e K) (A.e Z₀)
      P.Q (A.e t.T.first.R) Z O F G Q R h)
    (listed : t.T.M₁.Listed A.length S₀)
    (charts : P.ListedCharts K Q R h Z O F G U S₀) :
    A.Signed K Z₀ c (A.e d) := by
  obtain ⟨B,k,t₁⟩ := t.T.clear_rows D
  obtain ⟨C,l,t₂⟩ := certified t.table pal D t.C listed
  obtain ⟨L,a,m⟩ := t.T.W.intersect k l
  obtain ⟨D',base⟩ := t.choose_base a
  obtain ⟨H',f,g,lab⟩ := Pool.labels A.map.zfc (A.e A.P.X) (A.e A.length) (A.e K)
    P.Q (A.e t.T.first.R) Z J₀ O F G
  have v := o.data base (fun x i => ((m x).mp i).1) t₁
  have w := o.step pal two sum tr base (fun x i => ((m x).mp i).2) t₂ lab charts
  obtain ⟨_,_,inp⟩ := Pool.realize A.map.zfc v test.size lab s w
  exact ⟨a',b',ma,mb,Pool.signed A.map.zfc A.map.nat A.map.first test base.large
    t.paint ma mb inp⟩

end Product
end Setup
end Mixed
end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end
