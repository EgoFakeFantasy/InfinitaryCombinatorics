import Formalizations.CHBracket.ReadPairs
import Formalizations.CHBracket.Compress

/-!
# The relation associated to a function on unordered pairs

Form the graph by separation from the square times the palette. It
agrees with the original input on its entire domain.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Object
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open InfinitaryCombinatorics.Forcing InfinitaryCombinatorics.Forcing.Boolean
open Cardinal

namespace Unordered
variable {M : Structure.{1}} (I : kpair_convention_l.Interpretation M)

theorem to_relation (zf : M.Models ZF) {E c d F a : M.Domain} (s : Space_d E c)
    (hf : M.IsSetFunctionFromTo (canonical zf) F E d) (ha : M.mem a d) :
    ∃ R, Paint_d (canonical zf) d c R ∧ Matches (canonical zf) d E F R := by
  let J := canonical zf
  have hExt := zf.1
  obtain ⟨S,sq⟩ := ZF.exists_cartesianProduct zf J c c
  obtain ⟨X,hX⟩ := ZF.exists_cartesianProduct zf J S d
  obtainₛ R, hR := ⟪e ∈ X | pairCell_sat_l(e,F,a)⟫ using J
  have read x (hx : M.mem x c) y (hy : M.mem y c) n (hn : M.mem n d) :
      Edge_d J R x y n ↔ Read_d J F a x y n := by
    constructor
    · rintro ⟨t,ht,e,he,r⟩
      obtain ⟨v,i,j,m,hv,hij,g⟩ := ((hR e).mp r).2
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M he hv
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M ht hij
      exact g
    intro g
    obtain ⟨t,ht⟩ := J.total x y
    obtain ⟨e,he⟩ := J.total t n
    have hs := (sq _).mpr ⟨x,hx,y,hy,ht⟩
    exact ⟨t,ht,e,he,(hR e).mpr ⟨(hX _).mpr ⟨t,hs,n,hn,he⟩,t,x,y,n,he,ht,g⟩⟩
  refine ⟨R,?_,?_⟩
  · intro x hx y hy
    obtain ⟨n,hn,g⟩ := read_total J zf s hf ha hx hy
    refine ⟨⟨n,hn,(read x hx y hy n hn).mpr g⟩,?_,?_⟩
    · exact fun m hm e => (read y hy x hx m hm).mpr
        (read_swap J ((read x hx y hy m hm).mp e))
    exact fun i hi j hj e u => read_unique J zf hf
      ((read x hx y hy i hi).mp e) ((read x hx y hy j hj).mp u)
  intro u hu x y p n hn
  obtain ⟨hx,hy,ne⟩ := endpoints s hu p
  exact ((read x hx y hy n hn).trans (read_off J zf ne p)).symm

end Unordered

end InfinitaryCombinatorics.Formalizations.CHBracket.Object
