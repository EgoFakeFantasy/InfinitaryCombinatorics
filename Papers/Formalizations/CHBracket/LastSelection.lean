import Formalizations.CHBracket.LastGraph

/-!
# A two-color set selected in the final extension

The relation on indices can be read before the Sacks coordinate. The
enumeration of the actual vertices need not be in that earlier model.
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
variable {X Y F γ i B R : M.Domain} {Z W : A.N.Domain}
namespace Stage
variable {A : Mixed M} (t : A.Stage i) {Z W : A.N.Domain}
namespace SacksStep
variable {t : A.Stage i} (P : t.SacksStep) {Y : t.N.Domain}
open Last
variable {F c d a b : A.N.Domain} {L : t.N.Domain}

def Suitable (L : t.N.Domain) :=
  Good_d (S := t.N) (t.e A.P.X) P.Q P.V L

theorem select (u : P.Suitable L) :
    ∃ I, A.N.MemberSubset I (A.e A.P.X) ∧
      (∀ x, A.N.mem x (A.e A.P.X) → ∃ y, A.N.mem y I ∧ A.N.mem x y) ∧
      ∀ x y, A.N.mem x I → A.N.mem y I → x ≠ y → Rd_entry_d x y (t.j L) := by
  obtain ⟨Y,h,s⟩ := u
  obtain ⟨I,v,m,r⟩ := P.many h
  refine ⟨I,v,m,fun x y k l ne => ?_⟩
  obtain ⟨i,p,rfl,e,g,w⟩ := r x k
  obtain ⟨j,q,rfl,f,t',z⟩ := r y l
  obtain ⟨b,o,d,c⟩ := P.gen.directed p q g t'
  exact t.entry_iff.mp (s i e j f (fun a => ne (congrArg t.j a)) p (P.gen.proper _ g).1
    q (P.gen.proper _ t').1 w z b (P.gen.proper _ o).1 d c)

theorem thin (f : A.N.IsSetInjectionFromTo (pairing A.map.zfc) F (A.e A.P.X) (A.e A.length))
    (m : A.N.mem a d) (n : A.N.mem b d)
    (l : A.Link F c a b (t.j L)) (u : P.Suitable L) :
    Thin_d (pairing A.map.zfc) d (A.e A.P.X) (A.e A.length) c := by
  obtain ⟨I,v,h,q⟩ := P.select u
  apply Last.thin A.map.zfc A.final_regular f v h m n
  intro i j x y s r k o ne
  obtain ⟨_,_,x',y',p,t',e⟩ := (l.2 _ _).mp (q i j s r ne)
  obtain rfl := f.1.1.2 _ _ _ k p
  obtain rfl := f.1.1.2 _ _ _ o t'
  exact e

end SacksStep
end Stage
end Mixed
end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end
