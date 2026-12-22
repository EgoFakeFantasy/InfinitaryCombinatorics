import Formalizations.UniversalNull.PrefixOpen

/-! A prefix of length n scales the dyadic open-cover bound at k
to the bound at n+k. The null equivalence applies to arbitrary sets. -/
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

theoremₛ push_light (hw : M.IsOmega w) (power : pow P w) (hn : M.mem n w)
    (hk : M.mem k w) (sum : plus l n k) (sub : M.MemberSubset X P)
    (slice : Slice_d pairs w P n a X Y) (light : Light_d pairs w P k X) :
    Light_d pairs w P l Y := by
  intro B cl by'
  obtain_dep ⟨A,pull⟩ := pull_exists Z w P n a B
  have ca := pull_clopen Z hw power hn pull cl
  have ax : M.MemberSubset A X := by
    intro x hx
    obtain_dep ⟨xp,y,hy,xy⟩ := (pull x).mp hx
    obtain_dep ⟨_,u,hu,uy⟩ := (slice y).mp (by' y hy)
    exact (injective Z hw power (sub u hu) xp uy xy) ▸ hu
  have ab : Slice_d pairs w P n a A B := by
    intro y
    constructor
    · intro hy
      obtain_dep ⟨yp,x,hx,xy⟩ := (slice y).mp (by' y hy)
      exact ⟨yp,x,(pull x).mpr ⟨sub x hx,y,hy,xy⟩,xy⟩
    rintro ⟨yp,x,hx,xy⟩
    obtain_dep ⟨_,u,hu,xu⟩ := (pull x).mp hx
    exact (unique Z hw power hn (cl.1 u hu) yp xu xy) ▸ hu
  exact (tiny_slice Z hw power hn hk sum ca.1 ab).mp (light A ca ax)

theoremₛ pull_light (hw : M.IsOmega w) (power : pow P w) (hn : M.mem n w)
    (hk : M.mem k w) (sum : plus l n k) (sub : M.MemberSubset Y P)
    (pull : Pull_d pairs w P n a Y X) (light : Light_d pairs w P l Y) :
    Light_d pairs w P k X := by
  intro A cl ax
  obtain_dep ⟨B,ab⟩ := slice_exists Z w P n a A
  refine (tiny_slice Z hw power hn hk sum cl.1 ab).mpr
    (light B (push_clopen Z hw power hn ab cl) ?_)
  intro y hy
  obtain_dep ⟨yp,x,hx,xy⟩ := (ab y).mp hy
  obtain_dep ⟨_,v,hv,xv⟩ := (pull x).mp (ax x hx)
  exact (unique Z hw power hn (sub v hv) yp xv xy) ▸ hv

theoremₛ null_slice (hw : M.IsOmega w) (power : pow P w) (hn : M.mem n w)
    (sub : M.MemberSubset X P) (slice : Slice_d pairs w P n a X Y) :
    Null_d pairs w P X ↔ Null_d pairs w P Y := by
  constructor
  · intro nx
    refine ⟨fun y hy => ((slice y).mp hy).1,?_⟩
    intro k hk
    obtain_dep ⟨l,sum,_⟩ := ZF.ordinalAddition_existsUnique zf pairs n ((hw.isOrdinal kp).mem hk)
    obtain_dep ⟨U,op,thin,xu⟩ := nx.2 k hk
    obtain_dep ⟨V,uv⟩ := slice_exists Z w P n a U
    have sm := push_light Z hw power hn hk sum op.1 uv thin
    refine ⟨V,push_open Z hw power hn uv op,?_,?_⟩
    · exact fun B cl bv => soften Z (sm B cl bv) (add_ge Z hw hn hk sum) (fun _ h => h)
    intro y hy
    obtain_dep ⟨yp,x,hx,xy⟩ := (slice y).mp hy
    exact (uv y).mpr ⟨yp,x,xu x hx,xy⟩
  intro ny
  refine ⟨sub,?_⟩
  intro k hk
  obtain_dep ⟨l,sum,_⟩ := ZF.ordinalAddition_existsUnique zf pairs n ((hw.isOrdinal kp).mem hk)
  obtain_dep ⟨V,op,thin,yv⟩ := ny.2 l (ZF.ordinalAddition_mem_omega zf pairs hw hn hk sum)
  obtain_dep ⟨U,vu⟩ := pull_exists Z w P n a V
  refine ⟨U,pull_open Z hw power hn vu op,pull_light Z hw power hn hk sum op.1 vu thin,?_⟩
  intro x hx
  obtain_dep ⟨y,yp,xy⟩ := attach Z hw power hn a x
  exact (vu x).mpr ⟨sub x hx,y,yv y ((slice y).mpr ⟨yp,x,hx,xy⟩),xy⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
