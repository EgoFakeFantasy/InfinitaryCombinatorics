import Formalizations.UniversalNull.PrefixScale

/-! Clopen sets and open sets in a single cylinder. Inverse images
are taken on the full Cantor space even for sets crossing its boundary. -/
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

variable (K₀ : kpair_convention_l.Interpretation M) in
set_predicate Pull_d / pull_m (w P n a Y X) in M using K₀ :=
  ⟪∀ x, x ∈ X ↔ x ∈ P ∧ ∃ y ∈ Y, attach_sat_l(w,n,a,x,y)⟫

theoremₛ slice_exists (w P n a X : M.Domain) : ∃ Y, Slice_d pairs w P n a X Y := by
  obtainₛ Y,cut := ⟪y ∈ P | ∃ x ∈ X, attach_sat_l(w,n,a,x,y)⟫ using pairs
  exact ⟨Y,cut⟩

theoremₛ pull_exists (w P n a Y : M.Domain) : ∃ X, Pull_d pairs w P n a Y X := by
  obtainₛ X,cut := ⟪x ∈ P | ∃ y ∈ Y, attach_sat_l(w,n,a,x,y)⟫ using pairs
  exact ⟨X,cut⟩

theoremₛ push_inside (hw : M.IsOmega w) (power : pow P w) (hn : M.mem n w)
    (hm : M.mem m w) (sum : plus k n m) (slice : Slice_d pairs w P n a X Y)
    (ax : Attach_d pairs w n a x y) (inside : Inside_d M P X m x) :
    Inside_d M P Y k y := by
  intro v hv eq
  have nm : M.MemberSubset n k := fun j hj =>
    ZF.ordinalAddition_left_member_mem_value zf pairs ((hw.isOrdinal kp).mem hn)
      ((hw.isOrdinal kp).mem hm) hj sum
  obtain_dep ⟨u,hu,au⟩ := strip Z hw power (link ax.1 (trim nm eq))
  exact (slice v).mpr ⟨hv,u,inside u hu ((agreement Z hw hn hm sum ax au).mpr eq),au⟩

theoremₛ pull_inside (hw : M.IsOmega w) (power : pow P w) (hn : M.mem n w)
    (hm : M.mem m w) (pull : Pull_d pairs w P n a Y X)
    (ax : Attach_d pairs w n a x y) (inside : Inside_d M P Y m y) :
    Inside_d M P X m x := by
  intro u hu eq
  obtain_dep ⟨v,hv,au⟩ := attach Z hw power hn a u
  obtain_dep ⟨k,sum,_⟩ := ZF.ordinalAddition_existsUnique zf pairs n ((hw.isOrdinal kp).mem hm)
  exact (pull u).mpr ⟨hu,v,inside v hv
    (trim (add_ge Z hw hn hm sum) ((agreement Z hw hn hm sum ax au).mp eq)),au⟩

theoremₛ push_open (hw : M.IsOmega w) (power : pow P w) (hn : M.mem n w)
    (slice : Slice_d pairs w P n a X Y) (op : Open_d M w P X) : Open_d M w P Y := by
  refine ⟨fun y h => ((slice y).mp h).1,?_⟩
  intro y hy
  obtain_dep ⟨_,x,hx,ax⟩ := (slice y).mp hy
  obtain_dep ⟨m,hm,ins⟩ := op.2 x hx
  obtain_dep ⟨k,sum,_⟩ := ZF.ordinalAddition_existsUnique zf pairs n ((hw.isOrdinal kp).mem hm)
  exact ⟨k,ZF.ordinalAddition_mem_omega zf pairs hw hn hm sum,
    push_inside Z hw power hn hm sum slice ax ins⟩

theoremₛ pull_open (hw : M.IsOmega w) (power : pow P w) (hn : M.mem n w)
    (pull : Pull_d pairs w P n a Y X) (op : Open_d M w P Y) : Open_d M w P X := by
  refine ⟨fun x h => ((pull x).mp h).1,?_⟩
  intro x hx
  obtain_dep ⟨_,y,hy,ax⟩ := (pull x).mp hx
  obtain_dep ⟨m,hm,ins⟩ := op.2 y hy
  exact ⟨m,hm,pull_inside Z hw power hn hm pull ax ins⟩

theoremₛ push_clopen (hw : M.IsOmega w) (power : pow P w) (hn : M.mem n w)
    (slice : Slice_d pairs w P n a X Y) (cl : Clopen_d M w P X) : Clopen_d M w P Y := by
  obtain_dep ⟨_,m,hm,dec⟩ := cl
  obtain_dep ⟨k,sum,_⟩ := ZF.ordinalAddition_existsUnique zf pairs n ((hw.isOrdinal kp).mem hm)
  refine ⟨fun y h => ((slice y).mp h).1,k,ZF.ordinalAddition_mem_omega zf pairs hw hn hm sum,?_⟩
  intro y hy
  obtain_dep ⟨_,x,hx,ax⟩ := (slice y).mp hy
  exact push_inside Z hw power hn hm sum slice ax (dec x hx)

theoremₛ pull_clopen (hw : M.IsOmega w) (power : pow P w) (hn : M.mem n w)
    (pull : Pull_d pairs w P n a Y X) (cl : Clopen_d M w P Y) : Clopen_d M w P X := by
  obtain_dep ⟨_,m,hm,dec⟩ := cl
  refine ⟨fun x h => ((pull x).mp h).1,m,hm,?_⟩
  intro x hx
  obtain_dep ⟨_,y,hy,ax⟩ := (pull x).mp hx
  exact pull_inside Z hw power hn hm pull ax (dec y hy)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
