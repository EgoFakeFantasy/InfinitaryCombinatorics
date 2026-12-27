import Formalizations.CHBracket.PairSpace

/-!
# From a symmetric relation to a function on two-element sets

The value does not depend on which endpoint is listed first. The
function is constructed by replacement inside the model.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Object
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open InfinitaryCombinatorics.Forcing InfinitaryCombinatorics.Forcing.Boolean
open Cardinal

namespace Unordered
variable {M : Structure.{1}} (I : kpair_convention_l.Interpretation M)

set_predicate Value_d / functionValue_m (c d R u n) in M using I :=
  ⟪n ∈ d ∧ ∃ x ∈ c, ∃ y ∈ c, ¬ Formula.satisfies_extensionalEq_iff_eq(x,y) ∧
    pair_sat_l(u,x,y) ∧ edge_sat_l(R,x,y,n)⟫

def Matches (d E F R : M.Domain) : Prop :=
  ∀ u, M.mem u E → ∀ x y, Pair_d u x y → ∀ n, M.mem n d →
    (M.PairMember I u n F ↔ Edge_d I R x y n)

variable {u x y c d E R n : M.Domain}

theorem endpoints (s : Space_d E c) (hu : M.mem u E) (p : Pair_d u x y) :
    M.mem x c ∧ M.mem y c ∧ x ≠ y := by
  obtain ⟨a,ha,b,hb,ne,q⟩ := (s _).mp hu
  rcases sides q p ne with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨ha,hb,ne⟩
  exact ⟨hb,ha,fun e => ne e.symm⟩

theorem value_iff (paint : Paint_d I d c R) (s : Space_d E c) (hu : M.mem u E)
    (p : Pair_d u x y) (hn : M.mem n d) :
    Value_d I c d R u n ↔ Edge_d I R x y n := by
  obtain ⟨hx,hy,ne⟩ := endpoints s hu p
  constructor
  · rintro ⟨_,a,_,b,_,_,q,e⟩
    rcases sides p q ne with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact e
    exact (paint _ hy _ hx).2.1 n hn e
  exact fun e => ⟨hn,x,hx,y,hy,ne,p,e⟩

theorem to_function (zf : M.Models ZF) (s : Space_d E c) (paint : Paint_d I d c R) :
    ∃ F, M.IsSetFunctionFromTo I F E d ∧ Matches I d E F R := by
  have hExt := zf.1
  obtainₛ F, funF, read := ⟪u ∈ E ↦ n ∈ d | functionValue_sat_l(c,d,R,u,n)⟫ using I
  case total =>
    intro u hu
    obtain ⟨x,hx,y,hy,ne,p⟩ := (s u).mp hu
    obtain ⟨n,hn,e⟩ := (paint x hx y hy).1
    exact ⟨n,hn,x,hx,y,hy,ne,p,e⟩
  case unique =>
    intro u hu n m a b
    obtain ⟨x,hx,y,hy,_,p⟩ := (s u).mp hu
    exact (paint x hx y hy).2.2 _ a.1 _ b.1
      ((value_iff I paint s hu p a.1).mp a) ((value_iff I paint s hu p b.1).mp b)
  case bound => exact fun _ _ _ h => h.1
  refine ⟨F,funF,fun u hu x y p n hn => ?_⟩
  exact (read u n).trans ((and_iff_right hu).trans (value_iff I paint s hu p hn))

end Unordered

end InfinitaryCombinatorics.Formalizations.CHBracket.Object
