import Formalizations.UniversalNull.PrefixRemainder

/-! Give every source a distinct tail after its reserved prefix.
The resulting product of target cylinders has a uniform internal depth. -/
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

open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
variable {N O e o : M.Domain}

variable (K₀ : kpair_convention_l.Interpretation M) in
set_predicate Center_d / center_m (w j m I c y) in M using K₀ :=
  ⟪∃ k a t s, tile_sat_l(c,k,m,a) ∧ t ⊆ j ∧ CantorMass.agree_sat_l(j,t,a) ∧
    entry_sat_l(c,s,I) ∧ attach_sat_l(w,m,t,s,y)⟫

theoremₛ centers (hw : M.IsOmega w) (power : pow P w) (hm : M.mem m w) (jm : M.MemberSubset j m)
    (fin : Finite_d pairs w C) (src : Sources_d M L j m Y C) :
    ∃ E, Targets_d pairs P j C E := by
  obtain_dep ⟨i,hi,le⟩ := fin
  have wo := hw.isOrdinal kp
  have ip : M.MemberSubset i P := by
    intro s si
    exact (power s).mpr (wo.transitive.memberSubset (wo.transitive i hi s si))
  obtain_dep ⟨I,inj⟩ := CantorMass.trans Z le (CantorMass.inc Z ip)
  obtainₛ E,fn,read := ⟪c ∈ C ↦ y ∈ P | y ∈ P ∧ center_sat_l(w,j,m,I,c,y)⟫ using pairs
  case total =>
    intro c hc
    obtain_dep ⟨k,_,a,_,_,_,ct⟩ := (src c).mp hc
    obtain_dep ⟨t,_,tj,_,_,pa⟩ := decompose Z j a
    obtain_dep ⟨s,_,cs⟩ := inj.1.2.2 c hc
    obtain_dep ⟨y,hy,sy⟩ := attach Z hw power hm t s
    exact ⟨y,hy,k,a,t,s,ct,tj,patch_on pa,cs,sy⟩
  case unique =>
    rintro c _ y v ⟨hy,k,a,t,s,ct,tj,ta,cs,sy⟩ ⟨hv,l,b,u,r,dt,uj,ub,cr,rv⟩
    obtain ⟨rfl,_,rfl⟩ := tile_unique ct dt
    have eq := same_on Z (link ta (flip ub)) tj uj
    have eq' := inj.1.1.2 c s r cs cr
    subst u r
    exact unique Z hw power hm hy hv sy rv
  refine ⟨E,⟨fn,?_⟩,?_⟩
  · intro c d y cy dy
    obtain_dep ⟨_,_,_,_,t,s,_,_,_,cs,sy⟩ := (read c y).mp cy
    obtain_dep ⟨_,_,_,_,u,r,_,_,_,dr,ry⟩ := (read d y).mp dy
    have eq := injective Z hw power (inj.1.output_mem_of_pairMember cs) (inj.1.output_mem_of_pairMember dr)
      sy (show Attach_d pairs w m t r y from ⟨sy.1,ry.2⟩)
    subst r
    exact inj.2 c d s cs dr
  intro c _ k i a y ct cy
  obtain_dep ⟨_,_,l,b,t,s,dt,tj,tb,_,sy⟩ := (read c y).mp cy
  obtain ⟨rfl,rfl,rfl⟩ := tile_unique ct dt
  refine ⟨link (flip tb) (trim jm sy.1),?_⟩
  rintro d hd ⟨i',b',dt',by'⟩
  obtain_dep ⟨_,eq,bm,_,v,vb,vj⟩ := source_info src hd dt'
  subst i'
  exact vj (tj v ((sy.1 v (bm v vb)).mpr ((by' v (bm v vb)).mp vb)))

theoremₛ target_box (hw : M.IsOmega w) (power : pow P w)
    (hm : M.mem m w) (jm : M.MemberSubset j m) (nj : M.MemberSubset n j)
    (fin : Finite_d pairs w C) (src : Sources_d M L j m Y C) :
    ∃ E r, M.mem r w ∧ M.IsSetInjectionFromTo pairs E C P ∧
      ∀ B, M.IsSetFunctionFromTo pairs B C P →
      (∀ c x y, ent c x E → ent c y B → CantorMass.Agree_d M r x y) → Targets_d pairs P n C B := by
  obtain_dep ⟨E,tgt⟩ := centers Z hw power hm jm fin src
  obtain_dep ⟨r,hr,mr,dist⟩ := target_depth Z hw power hm fin tgt
  refine ⟨E,r,hr,tgt.1,?_⟩
  intro B fn near
  refine ⟨⟨fn,?_⟩,?_⟩
  · intro c d y cy dy
    obtain_dep ⟨u,_,cu⟩ := tgt.1.1.2.2 c (fn.input_mem_of_pairMember cy)
    obtain_dep ⟨v,_,dv⟩ := tgt.1.1.2.2 d (fn.input_mem_of_pairMember dy)
    exact dist r (fun _ h => h) c d u v cu dv (link (near c u y cu cy) (flip (near d v y dv dy)))
  intro c hc k i a y ct cy
  obtain_dep ⟨x,_,cx⟩ := tgt.1.1.2.2 c hc
  obtain ⟨ax,off⟩ := tgt.2 c hc k i a x ct cx
  have xy := trim mr (near c x y cx cy)
  refine ⟨trim nj (link ax (trim jm xy)),?_⟩
  rintro d hd ⟨l,b,dt,by'⟩
  have eq := (source_info src hd dt).2.1
  subst l
  exact off d hd ⟨m,b,dt,link by' (flip xy)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
