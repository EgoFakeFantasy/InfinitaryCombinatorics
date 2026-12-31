import Formalizations.CHBracket.CutSiblings
import Formalizations.CHBracket.MixedCombine
import Formalizations.CHBracket.CutFirstSplit
import Formalizations.CHBracket.QuotientInside

/-!
# The split directly above the generic root

Every condition of the quotient has two extensions with the very same
root, already separated at its first successor level. Siblings over a
common root have a live join.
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

theorem first_split :
    ∃ j, M.mem j t.T.κ₁ ∧ M.SuccessorOf j A.length ∧ t.T.first.Flexible A.length j := by
  have l := A.ready.2.1.2.1.isLimitOrdinal
  exact t.T.first_split (Cuts.Presentation.at_limits (π := t.T.ground) A.last t.repr A.count l) l

namespace Product
variable {t : A.Setup d c} (P : t.Product) {r s x y z a b i j X Y : M.Domain}

theorem split (h : P.L.Tail t.G r) (jk : M.mem j t.T.κ₁) (succ : M.SuccessorOf j A.length)
    (f : t.T.first.Flexible A.length j) :
    ∃ x y a b, P.L.Tail t.G x ∧ P.L.Tail t.G y ∧ t.T.first.Le x r ∧ t.T.first.Le y r ∧
      t.T.first.Cut j x a ∧ t.T.first.Cut j y b ∧ t.T.first.Apart a b := by
  obtain ⟨u,m,g⟩ := h
  obtain ⟨hr,ru⟩ := (P.L.single _ _).mp m
  obtain ⟨x,y,a,b,hx,hy,xr,yr,xu,yu,xa,yb,ab⟩ :=
    t.T.first.separate f succ.predecessor_mem jk hr ru
  exact ⟨x,y,a,b,(P.L.tail_iff hx xu).mpr g,(P.L.tail_iff hy yu).mpr g,xr,yr,xa,yb,ab⟩

theorem siblings (h : P.L.Tail t.G r) (k : P.L.Tail t.G s)
    (jk : M.mem j t.T.κ₁) (succ : M.SuccessorOf j A.length)
    (f : t.T.first.Flexible A.length j)
    (rx : t.T.first.Cut A.length r x) (sx : t.T.first.Cut A.length s x)
    (ra : t.T.first.Cut j r a) (sb : t.T.first.Cut j s b) (ab : t.T.first.Apart a b) :
    ∃ v, P.L.Tail t.G v ∧ t.T.first.Cut A.length v x ∧
      t.T.first.Join r s v ∧ t.T.first.Meet v a r ∧ t.T.first.Meet v b s := by
  have m := P.L.one.has h
  obtain ⟨v,_,hv,vx,_,_,e,u,w⟩ := t.T.first.siblings t.amalgamation.2.1 f
    succ.predecessor_mem jk m (P.L.one.has k) rx sx ra sb ab
  exact ⟨v,(P.L.tail_iff hv vx).mpr ((P.L.tail_iff m rx).mp h),vx,e,u,w⟩

theorem common_root (h : P.L.Tail t.G r) (k : P.L.Tail t.G s) :
    ∃ x y u, P.L.Tail t.G x ∧ P.L.Tail t.G y ∧
      t.T.first.Cut A.length x u ∧ t.T.first.Cut A.length y u ∧
      t.T.first.Le x r ∧ t.T.first.Le y s := by
  obtain ⟨d,x,y,m,e,l,w⟩ := P.L.synchronize t.gen h k
  obtain ⟨_,_,u,_,a,b⟩ := t.C.parts (P.L.two.has m) e
  obtain ⟨i,j⟩ := P.L.components m e
  exact ⟨x,y,u,i,j,a,b,l,w⟩

end Product
end Setup
end Mixed
end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end
