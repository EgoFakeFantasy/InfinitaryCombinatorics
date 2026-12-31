import MathiasDenseTrace
import TraceReflection
import DenseDiagonal

/-! One Mathias real diagonalizes all sections reflected at its stage. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Mathias
variable {ω top w z₀ o e N θ U Q O I z d l h g c κ A L B S D V T X Y R E J F K H G i j k m n a b s x y p q r u v f t P W γ δ α : M.Domain}

open Characteristics.Cone

/-- The reservoir belongs to the reflected section. The tail of
the Mathias real is therefore almost contained in a member of the
original section. One generic real works for all sections at once. -/
theoremₛ meet_reflected {N : Structure.{u}} (z : N.Models ZFC)
    (hw : M.IsOmega w) (pos : Poset_d pairs w A T top)
    (j : M.Domain → N.Domain) (inj : Function.Injective j)
    (full : ∀ a y, N.mem y (j a) ↔ ∃ c, M.mem c a ∧ j c = y)
    {H} (sub : N.MemberSubset H (j A))
    (gen : Generic_d M A T A (fun p => N.mem (j p) H))
    {k F Q : N.Domain} (dense : Refines_d N (j w) k F)
    (read : ∀ X Y, N.MemberSubset X (j w) →
      (Entry_d N X Y Q ↔ InfiniteReal_d N (j w) Y ∧ N.MemberSubset Y X))
    (refl : RowTrace.Reflects M N j (j w) k F Q) :
    ∃ X, InfiniteReal_d N (j w) X ∧
      ∀ i, N.mem i k → ∃ Y, Entry_d N i Y F ∧ Almost N (j w) X Y := by
  obtain_dep ⟨U,uw,big,tail⟩ := real Z z hw pos j inj full sub gen
  refine ⟨U,⟨uw,big⟩,?_⟩
  intro i hi
  obtain_dep ⟨L,law⟩ := refl i hi
  obtain_dep ⟨p,hp,s,a,ps,al⟩ := meet_section Z pos gen (L := L) (by
    intro X inf
    have xi := (CountableSupport.infinite_iff j inj full).mpr inf
    obtain_dep ⟨Y,yi,yx,iy⟩ := dense i hi (j X) xi
    obtain_dep ⟨B,hb,hit⟩ := (law X).2 xi.1 ⟨Y,yi.1,iy,(read _ _ xi.1).mpr ⟨yi,yx⟩⟩
    obtain ⟨bi,bx⟩ := (read _ _ xi.1).mp hit
    exact ⟨B,hb,(CountableSupport.infinite_iff j inj full).mp bi,(subset_iff j inj full).mp bx⟩)
  exact ⟨j a,((law a).1.mp al).2,tail p s a hp ps⟩

end Mathias

end InfinitaryCombinatorics.CountableSupport
