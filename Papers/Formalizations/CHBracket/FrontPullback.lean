import Formalizations.CHBracket.PackingFinite
import Formalizations.CHBracket.MixedTailRead
import Formalizations.CHBracket.FrontBranches

/-!
# Returning a finite expansion to the ground model

Both the finite set of nodes and the individual remaining masks are
pulled back. This uses internal finiteness throughout.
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
open Axiomatization

theorem finite_checked {X : M.Domain} (f : Finite_d (pairing A.P.z) A.P.ω X) :
    Finite_d (pairing A.map.zfc) (A.e A.P.ω) (A.e X) := by
  obtain ⟨n,h,e,v⟩ := f
  exact ⟨_,A.mem_iff.mpr h,_,image_injection_l A.e A.map.inj A.map.full v⟩

theorem pull_subfinite {X : M.Domain} {Y : A.N.Domain}
    (f : Finite_d (pairing A.P.z) A.P.ω X) (s : A.N.MemberSubset Y (A.e X)) :
    ∃ Z, M.MemberSubset Z X ∧ A.e Z = Y :=
  A.pull_finite (ZF.finite_subset_l _ (ZFC.models_zf_l A.map.zfc) (A.finite_checked f) s) s

namespace Setup
variable {A : Mixed M} {d : M.Domain} {c : A.N.Domain} (t : A.Setup d c)
open Independent

namespace Product
variable {t : A.Setup d c} (P : t.Product)
variable {p q B U V H W : A.N.Domain} {r s x y z a b i j X Y : M.Domain}
open ReadingRows Axiomatization
variable {g₀ : t.GradingData} {i₀ m₀ n₀ r₀ p₀ q₀ F₀ C₀ : M.Domain}
variable {F C Z n j' i' p' q' : A.N.Domain}
open Cuts.Reading Cuts.Packing
variable {Q R O G h a' b' : A.N.Domain} {K L N E I D T : M.Domain}
variable {C₁ A₀ U₀ V₀ B₀ T₀ a₀ b₀ j₀ t₀ v₀ : M.Domain}

theorem expansion_set (v : g₀.actual.Branches (A.e A.length) (A.e a) (A.e A₀) V) :
    ∃ U, Finite_d (pairing A.P.z) A.P.ω U ∧ A.e U = V := by
  have zf' := ZFC.models_zf_l A.P.z
  obtain ⟨D,d'⟩ := ZF.exists_powerSet zf' A₀
  obtain ⟨X,x⟩ := KP.kprod_exists_l A.ground_kp t.T.first.B D
  have s : A.N.MemberSubset V (A.e X) := by
    intro z m
    obtain ⟨p,C,l⟩ := v.pairs _ m
    obtain ⟨hp,_,sub,_⟩ := v.nodes p C ⟨_,l,m⟩
    obtain ⟨r,b,rfl⟩ := (A.map.full t.T.first.B _).mp hp
    obtain ⟨B,c,rfl⟩ := A.pull_finite
      (ZF.finite_subset_l _ (ZFC.models_zf_l A.map.zfc) v.budget.2 sub) sub
    obtain ⟨y,h⟩ := (kp_pair_l A.ground_kp).total r B
    exact (A.map.full _ _).mpr ⟨_,(x _).mpr ⟨_,b,_,(d' _).mpr c,h⟩,
      kpair_unique_l _ A.map.zfc.1 (A.pair_iff.mp h) l⟩
  obtain ⟨U,_,h,l⟩ := Mad.Blocks.finite_pull A.P.z A.map.zfc A.e A.map.inj A.map.full
    A.P.hw A.map.nat s v.fin
  exact ⟨U,h,l⟩

theorem expansion (v : g₀.actual.Branches (A.e A.length) (A.e a) (A.e A₀) V) :
    ∃ U, g₀.first.Branches A.length a A₀ U ∧ A.e U = V := by
  obtain ⟨U,f,rfl⟩ := expansion_set (g₀ := g₀) v
  obtain ⟨D,u,e⟩ := pull_budget (g₀ := g₀) v.budget
  obtain rfl := A.map.inj e
  refine ⟨U,⟨A.P.hw,t.T.move,u,pull_back (g₀ := g₀) v.tail,f,?_,?_,?_⟩,rfl⟩
  · intro z m
    obtain ⟨p,C,l⟩ := v.pairs _ (A.mem_iff.mpr m)
    obtain ⟨hp,_,sub,_⟩ := v.nodes p C ⟨_,l,A.mem_iff.mpr m⟩
    obtain ⟨r,_,rfl⟩ := (A.map.full t.T.first.B _).mp hp
    obtain ⟨B,_,rfl⟩ := A.pull_subfinite u.2 sub
    exact ⟨r,B,A.pair_iff.mpr l⟩
  · intro p C m
    obtain ⟨hp,c,s,e'⟩ := v.nodes _ _ (A.entry_iff.mp m)
    exact ⟨A.mem_iff.mp hp,A.cut_iff.mpr c,
      fun _ h => A.mem_iff.mp (s _ (A.mem_iff.mpr h)),A.mask_iff.mpr e'⟩
  intro p C m b
  obtain ⟨z,h⟩ := b
  obtain ⟨D',i,n,j,q,r,x,o,y,l⟩ := v.split _ _ (A.entry_iff.mp m) ⟨_,A.mem_iff.mpr h⟩
  obtain ⟨i',_,rfl⟩ := (A.map.full g₀.first.E _).mp x.1
  obtain ⟨n',_,rfl⟩ := (A.map.full A.P.ω _).mp x.2.1
  obtain ⟨j',_,rfl⟩ := (A.map.full A.P.ω _).mp x.2.2.1
  obtain ⟨B,_,rfl⟩ := A.pull_subfinite u.2 (v.nodes _ _ y).2.2.1
  obtain ⟨q',_,rfl⟩ := (A.map.full t.T.first.B _).mp (v.nodes _ _ y).1
  obtain ⟨r',_,rfl⟩ := (A.map.full t.T.first.B _).mp (v.nodes _ _ l).1
  exact ⟨_,_,_,_,_,_,A.peel_iff.mpr x,A.fork_iff.mpr o,A.entry_iff.mpr y,A.entry_iff.mpr l⟩

end Product
end Setup
end Mixed
end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end
