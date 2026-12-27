import Formalizations.CHBracket.FunctionGraph

/-!
# Extending a function by an arbitrary diagonal value

On distinct arguments use the value of the unordered pair. The order
of the arguments and the choice of a diagonal label have no effect
on the resulting spectrum.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Object
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open InfinitaryCombinatorics.Forcing InfinitaryCombinatorics.Forcing.Boolean
open Cardinal

namespace Unordered
variable {M : Structure.{1}} (I : kpair_convention_l.Interpretation M)

set_predicate Read_d / readPair_m (F a x y n) in M using I :=
  ⟪(Formula.satisfies_extensionalEq_iff_eq(x,y) ∧
      Formula.satisfies_extensionalEq_iff_eq(n,a)) ∨
    (¬ Formula.satisfies_extensionalEq_iff_eq(x,y) ∧
      ∃ u, pair_sat_l(u,x,y) ∧ Formula.satisfies_orderedPairMem_iff(u,n,F))⟫

set_predicate Cell_d / pairCell_m (e F a) in M using I :=
  ⟪∃ t x y n, kpair_sat_l(e,t,n) ∧ kpair_sat_l(t,x,y) ∧ readPair_sat_l(F,a,x,y,n)⟫

variable {F a x y n c E d u : M.Domain}

theorem read_swap (h : Read_d I F a x y n) : Read_d I F a y x n := by
  rcases h with ⟨rfl,rfl⟩ | ⟨ne,u,p,e⟩
  · exact .inl ⟨rfl,rfl⟩
  exact .inr ⟨fun e => ne e.symm,u,swap p,e⟩

theorem read_off (zf : M.Models ZF) (ne : x ≠ y) (p : Pair_d u x y) :
    Read_d I F a x y n ↔ M.PairMember I u n F := by
  constructor
  · rintro (⟨e,_⟩ | ⟨_,v,q,t⟩)
    · exact (ne e).elim
    have eq : v = u := zf.1.eq_of_same_members _ _ (fun z => (q z).trans (p z).symm)
    exact eq ▸ t
  exact fun e => .inr ⟨ne,u,p,e⟩

theorem read_total (zf : M.Models ZF) (s : Space_d E c)
    (hf : M.IsSetFunctionFromTo I F E d) (ha : M.mem a d)
    (hx : M.mem x c) (hy : M.mem y c) : ∃ n, M.mem n d ∧ Read_d I F a x y n := by
  by_cases e : x = y
  · exact ⟨a,ha,.inl ⟨e,rfl⟩⟩
  obtain ⟨u,p⟩ := KP.exists_pair (ZF.modelsKP zf) x y
  obtain ⟨n,hn,l⟩ := hf.2.2 u ((s u).mpr ⟨x,hx,y,hy,e,p⟩)
  exact ⟨n,hn,.inr ⟨e,u,p,l⟩⟩

theorem read_unique (zf : M.Models ZF) (hf : M.IsSetFunctionFromTo I F E d)
    {m} (g : Read_d I F a x y n) (h : Read_d I F a x y m) : n = m := by
  by_cases e : x = y
  · have l {i} (r : Read_d I F a x y i) : i = a :=
      r.elim And.right (fun u => (u.1 e).elim)
    exact (l g).trans (l h).symm
  obtain ⟨u,p⟩ := KP.exists_pair (ZF.modelsKP zf) x y
  exact hf.1.2 _ _ _ ((read_off I zf e (u := u) p).mp g) ((read_off I zf e p).mp h)

end Unordered

end InfinitaryCombinatorics.Formalizations.CHBracket.Object
