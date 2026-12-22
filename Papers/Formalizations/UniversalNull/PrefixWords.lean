import Formalizations.UniversalNull.PrefixTail

/-! Exact word counts for prefix changes, before any passage to
open covers. All decisions and lengths belong to the model. -/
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

theoremₛ padded (hw : M.IsOmega w) (power : pow P w) (hn : M.mem n w)
    (hm : M.mem m w) (sum : plus k n m) (hx : M.mem x P) (hy : M.mem y P)
    (ax : Attach_d pairs w n a x y) : M.MemberSubset x m ↔ M.MemberSubset y k := by
  have wo := hw.isOrdinal kp
  constructor
  · intro sub j jy
    apply (ZF.ordinalAddition_mem_iff zf pairs (wo.mem hm) sum).mpr
    by_cases h : M.mem j n
    · exact .inl h
    obtain_dep ⟨i,hi,ji⟩ := offset Z hw hn ((power y).mp hy j jy) h
    exact .inr ⟨i,sub i ((ax.2 i hi j ji).mp jy),ji⟩
  intro sub i ix
  have hi := (power x).mp hx i ix
  obtain_dep ⟨j,ji,_⟩ := ZF.ordinalAddition_existsUnique zf pairs n (wo.mem hi)
  exact (ZF.ordinalAddition_values_mem_iff zf pairs (wo.mem hn) (wo.mem hi) (wo.mem hm)
    ji sum).mp (sub j ((ax.2 i hi j ji).mpr ix))

theoremₛ agreement (hw : M.IsOmega w) (_hn : M.mem n w) (hm : M.mem m w)
    (sum : plus k n m) (ax : Attach_d pairs w n a x y) (au : Attach_d pairs w n a u v) :
    CantorMass.Agree_d M m x u ↔ CantorMass.Agree_d M k y v := by
  have wo := hw.isOrdinal kp
  constructor
  · intro eq j hj
    rcases (ZF.ordinalAddition_mem_iff zf pairs (wo.mem hm) sum).mp hj with jn | ⟨i,im,ji⟩
    · exact (ax.1 j jn).symm.trans (au.1 j jn)
    have hi := wo.transitive m hm i im
    exact (ax.2 i hi j ji).trans ((eq i im).trans (au.2 i hi j ji).symm)
  intro eq i im
  have hi := wo.transitive m hm i im
  obtain_dep ⟨j,ji,_⟩ := ZF.ordinalAddition_existsUnique zf pairs n (wo.mem hi)
  have jk := (ZF.ordinalAddition_mem_iff zf pairs (wo.mem hm) sum).mpr (.inr ⟨i,im,ji⟩)
  exact (ax.2 i hi j ji).symm.trans ((eq j jk).trans (au.2 i hi j ji))

theoremₛ word_count (hw : M.IsOmega w) (power : pow P w) (hn : M.mem n w)
    (hm : M.mem m w) (sum : plus k n m) (sub : M.MemberSubset X P)
    (slice : Slice_d pairs w P n a X Y) (wa : Words_d M m X A) (wb : Words_d M k Y B) :
    card A B ∧ card B A := by
  have xp x (h : M.mem x A) := sub x ((wa x).mp h).1
  have yp y (h : M.mem y B) := ((slice y).mp ((wb y).mp h).1).1
  obtainₛ f,fn,graph := ⟪x ∈ A ↦ y ∈ B | y ∈ P ∧ attach_sat_l(w,n,a,x,y)⟫ using pairs
  case total => exact fun x _ => attach Z hw power hn a x
  case unique => exact fun _ _ _ _ h g => unique Z hw power hn h.1 g.1 h.2 g.2
  case bound =>
    rintro x y hx ⟨hy,ax⟩
    exact (wb y).mpr ⟨(slice y).mpr ⟨hy,x,((wa x).mp hx).1,ax⟩,
      (padded Z hw power hn hm sum (xp x hx) hy ax).mp ((wa x).mp hx).2⟩
  have eq : M.Equinumerous pairs A B := by
    refine ⟨f,⟨fn,?_⟩,?_⟩
    · intro x u y xy uy
      obtain ⟨hx,_,ax⟩ := (graph x y).mp xy
      obtain ⟨hu,_,au⟩ := (graph u y).mp uy
      exact injective Z hw power (xp x hx) (xp u hu) ax au
    intro y hy
    obtain_dep ⟨_,x,hx,ax⟩ := (slice y).mp ((wb y).mp hy).1
    have xa := (wa x).mpr ⟨hx,(padded Z hw power hn hm sum (sub x hx) (yp y hy) ax).mpr
      ((wb y).mp hy).2⟩
    exact ⟨x,xa,(graph x y).mpr ⟨xa,yp y hy,ax⟩⟩
  obtain_dep ⟨g,hg⟩ := eq.symm zf pairs
  obtain_dep ⟨h,hh⟩ := eq
  exact ⟨⟨h,hh.1⟩,g,hg.1⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
