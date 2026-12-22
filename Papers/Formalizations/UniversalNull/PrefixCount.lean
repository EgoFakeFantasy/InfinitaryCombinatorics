import Formalizations.UniversalNull.PrefixWords
import CantorBlocks
import CantorSum

/-! The product of both finite word spaces is exactly the space
of words of the ordinal sum length. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}

variable {A B C E F G H I J K L S U W Y v u z : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs

theoremₛ power_count (hw : M.IsOmega w) (power : pow P w) (hn : M.mem n w)
    (hm : M.mem m w) (sum : plus k n m) (pa : pow A n) (pb : pow B m)
    (pc : pow C k) (ab : M.IsCartesianProduct pairs W A B) :
    card W C ∧ card C W := by
  have wo := hw.isOrdinal kp
  have hk := ZF.ordinalAddition_mem_omega zf pairs hw hn hm sum
  have xp x (hx : M.mem x B) := (power x).mpr fun i hi => wo.transitive m hm i ((pb x).mp hx i hi)
  have yp y (hy : M.mem y C) := (power y).mpr fun i hi => wo.transitive k hk i ((pc y).mp hy i hi)
  obtainₛ f,fn,graph := ⟪r ∈ W ↦ y ∈ C | y ∈ P ∧
    ∃ a ∈ A, ∃ x ∈ B, kpair_sat_l(r,a,x) ∧ attach_sat_l(w,n,a,x,y)⟫ using pairs
  case total =>
    intro r hr
    obtain_dep ⟨a,ha,x,hx,key⟩ := (ab r).mp hr
    obtain_dep ⟨y,hy,ay⟩ := attach Z hw power hn a x
    exact ⟨y,hy,a,ha,x,hx,key,ay⟩
  case unique =>
    rintro r _ y v ⟨hy,a,_,x,_,key,ay⟩ ⟨hv,b,_,u,_,key',bv⟩
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M key key'
    exact unique Z hw power hn hy hv ay bv
  case bound =>
    rintro r y _ ⟨hy,a,_,x,hx,_,ay⟩
    exact (pc y).mpr ((padded Z hw power hn hm sum (xp x hx) hy ay).mp ((pb x).mp hx))
  have eq : M.Equinumerous pairs W C := by
    refine ⟨f,⟨fn,?_⟩,?_⟩
    · intro r s y ry sy
      obtain_dep ⟨_,_,a,ha,x,hx,key,ay⟩ := (graph r y).mp ry
      obtain_dep ⟨_,_,b,hb,u,hu,tag,by'⟩ := (graph s y).mp sy
      have eq := same_on Z (link ay.1 (flip by'.1)) ((pa a).mp ha) ((pa b).mp hb)
      subst b
      have id' := injective Z hw power (xp x hx) (xp u hu) ay by'
      subst u
      exact (pairs).unique key tag
    intro y hy
    obtain_dep ⟨a,_,an,_,_,patch⟩ := decompose Z n y
    obtain_dep ⟨x,hx,ax⟩ := strip Z hw power (patch_on patch)
    have ha := (pa a).mpr an
    have xb := (pb x).mpr ((padded Z hw power hn hm sum hx (yp y hy) ax).mpr ((pc y).mp hy))
    obtain_dep ⟨r,key⟩ := (pairs).total a x
    have hr := (ab r).mpr ⟨a,ha,x,xb,key⟩
    exact ⟨r,hr,(graph r y).mpr ⟨hr,yp y hy,a,ha,x,xb,key,ax⟩⟩
  obtain_dep ⟨g,hg⟩ := eq.symm zf pairs
  obtain_dep ⟨h,hh⟩ := eq
  exact ⟨⟨h,hh.1⟩,g,hg.1⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
