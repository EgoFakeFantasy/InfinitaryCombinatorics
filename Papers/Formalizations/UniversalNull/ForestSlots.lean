import Formalizations.UniversalNull.Front
import Formalizations.UniversalNull.Coordinates

/-! Level n is the product of one label for each slot in n × 𝒫(n).
The empty format is included. All lengths and assignments are internal. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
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

variable {I U J F G H K A S z B E Y W L Q : M.Domain}

section
variable (M : Structure.{u})
set_predicate Slot_d / slot_m (n i k x) in M :=
  ⟪∃ y, kpair_sat_l(i,k,y) ∧ y ⊆ n ∧ CantorMass.agree_sat_l(n,x,y)⟫

set_predicate Uses_d / uses_m (n b f k x a) in M :=
  ⟪(k ∈ n ∧ ∃ i, Slot_d(n,i,k,x) ∧ entry_sat_l(i,a,f)) ∨
    (k ∉ n ∧ Formula.satisfies_extensionalEq_iff_eq(a,b))⟫

set_predicate Records_d / records_m (I p f) in M :=
  ⟪∀ i ∈ I, ∀ k y, kpair_sat_l(i,k,y) → ∀ a, entry_sat_l(i,a,f) → label_sat_l(p,k,y,a)⟫
end

variable (hw : M.IsOmega w) (py : M.IsPowerSetOf P w) (hn : M.mem n w)
    (pn : M.IsPowerSetOf U n) (slots : M.IsCartesianProduct pairs I n U)
    (sys : System_d pairs w P X T R b D V)

include hw py hn pn slots in
theoremₛ slot_coords (hi : M.mem i I) (key : KPair_d M i k y) :
    M.mem k n ∧ M.mem k w ∧ M.MemberSubset y n ∧ M.mem y P := by
  obtain_dep ⟨l,hl,v,hv,pair⟩ := (slots i).mp hi
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair key
  have nw := (hw.isOrdinal kp).transitive.memberSubset hn
  exact ⟨hl,nw _ hl,(pn _).mp hv,(py _).mpr (fun j h => nw j ((pn _).mp hv j h))⟩

include pn slots in
theoremₛ slot_exists (hk : M.mem k n) (x : M.Domain) :
    ∃ i, M.mem i I ∧ Slot_d M n i k x := by
  obtainₛ y,cut := ⟪j ∈ n | j ∈ x⟫
  have hy := (pn y).mpr fun j h => ((cut j).mp h).1
  obtain_dep ⟨i,key⟩ := (pairs).total k y
  exact ⟨i,(slots i).mpr ⟨k,hk,y,hy,key⟩,y,key,(pn y).mp hy,
    fun j h => ⟨fun a => (cut j).mpr ⟨h,a⟩,fun a => ((cut j).mp a).2⟩⟩

include Z in
theoremₛ slot_unique (first : Slot_d M n i k x) (second : Slot_d M n j k x) : i = j := by
  obtain_dep ⟨y,ky,yn,xy⟩ := first
  obtain_dep ⟨v,kv,vn,xv⟩ := second
  have eq := Z.1.eq_of_same_members y v fun l =>
    ⟨fun h => (xv l (yn l h)).mp ((xy l (yn l h)).mpr h),
     fun h => (xy l (vn l h)).mp ((xv l (vn l h)).mpr h)⟩
  subst v
  exact kpair_unique_l M Z.1 ky kv

include hw py hn pn slots sys in
theoremₛ record (hp : M.mem p D) :
    ∃ f, M.IsSetFunctionFromTo pairs f I T ∧ Records_d M I p f := by
  have fp := ((sys.2.1 p).mp hp).1
  obtainₛ f,fn,read := ⟪i ∈ I ↦ a ∈ T | ∃ k y, kpair_sat_l(i,k,y) ∧ label_sat_l(p,k,y,a)⟫ using pairs
  case total =>
    intro i hi
    obtain_dep ⟨k,_,y,_,key⟩ := (slots i).mp hi
    obtain ⟨_,hk,_,hy⟩ := slot_coords Z hw py hn pn slots hi key
    obtain_dep ⟨a,_,lab⟩ := lookup Z sys.1 fp hk hy
    exact ⟨a,k,y,key,lab⟩
  case unique =>
    rintro _ _ _ _ ⟨_,_,key,lab⟩ ⟨_,_,key',lab'⟩
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M key key'
    exact unique Z fp lab lab'
  case bound => exact fun _ _ _ ⟨_,_,_,lab⟩ => label_mem Z fp lab
  refine ⟨f,fn,?_⟩
  intro i _ k y key a ia
  obtain_dep ⟨_,l,v,pair,lab⟩ := (read i a).mp ia
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair key
  exact lab


end InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
