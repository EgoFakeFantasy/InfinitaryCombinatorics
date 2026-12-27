import Formalizations.CHBracket.ClauseBoxes

/-!
# A bounded reading of an arbitrary new relation of options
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
open Palette Cuts.Reflection

theorem box_iff {x r k i a : M.Domain} (v : Box_d (S := M) x r k i a)
    (Z : A.N.Domain) :
    A.N.mem (A.e x) Z ↔ Cell_d (S := A.N) Z (A.e r) (A.e k) (A.e i) (A.e a) := by
  obtain ⟨_,_,_,_,_,_,p,b,c⟩ := v
  have h := box_of (A.pair_iff.mp p) (A.pair_iff.mp b) (A.pair_iff.mp c)
  refine ⟨fun z => ⟨_,z,h⟩,?_⟩
  rintro ⟨_,m,w⟩
  exact (box_unique A.map.zfc.1 w h) ▸ m

end Mixed
end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end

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

def Reads (Z : A.N.Domain) (N β : M.Domain) (F : t.T.M₀.X.Domain) :=
  ∀ r k i a, M.mem r N → M.mem k N → M.mem i N → M.mem a d →
    (Cell_d (S := A.N) Z (A.e r) (A.e k) (A.e i) (A.e a) ↔
      ∃ q, M.mem q β ∧ t.G q ∧ Option_d (S := M) F.val r k i a q)

include P in
theorem read_options (h : t.Closed) (m : M.mem N A.length) (Z : A.N.Domain) :
    ∃ β, M.mem β A.length ∧ ∃ F, Reads (t := t) Z N β F := by
  obtain ⟨W,s,w⟩ := small_boxes A.P.z A.ready.2.1 m t.table.dk
  have sub : M.MemberSubset W t.T.M₀.U := by
    intro z u
    obtain ⟨r,f,k,g,i,j,a,b,_,_,x,_,y,_,p,e,c⟩ := (w z).mp u
    have l := t.T.W.ord.transitive _ m
    exact t.T.M₀.pair_mem (t.T.M₀.pair_mem (t.T.W.small (l _ f)) (t.T.W.small (l _ g)) e)
      (t.T.M₀.pair_mem (t.T.W.small (l _ j))
        (t.T.W.small (t.T.W.ord.transitive _ t.table.dk _ b)) c) p
  obtain ⟨β,F,v,y,q⟩ := P.short_reading s Z
  have f := t.T.M₀.short_relation h.source A.ready.2.1 s (SmallSet_d.ordinal A.P.z v)
    sub (fun _ e => t.T.W.small (t.T.W.ord.transitive _ v _ e)) y
  refine ⟨β,v,⟨F,f⟩,fun r k i a u l e o => ?_⟩
  obtain ⟨z,b⟩ := box A.ground_kp r k i a
  have g := (w z).mpr ⟨r,u,k,l,i,e,a,o,b⟩
  refine (A.box_iff b Z).symm.trans ((q z g).trans ?_)
  refine exists_congr fun p => and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [option_iff]
  exact ⟨fun t => ⟨z,b,t⟩,fun ⟨_,c,t⟩ => (box_unique A.P.z.1 c b) ▸ t⟩

end Product
end Setup
end Mixed
end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end
