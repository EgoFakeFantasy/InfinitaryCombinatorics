import Formalizations.MeetingMADNegativeInner.NativeRandomGeneric

namespace Formalizations.MeetingMADNegativeInner
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.SetTheory.Descriptive

universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M Z.1 (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP zf

variable (M : Structure.{u}) in
set_predicate RandomGridRead_d / randomGridRead_m (J W F x i z) in M :=
  ⟪∃ t g a p, t ⊆ i ∧ CantorMass.agree_sat_l(i,t,x) ∧
    entry_sat_l(i,g,J) ∧ entry_sat_l(t,a,g) ∧ kpair_sat_l(p,i,a) ∧
    p ∈ W ∧ entry_sat_l(p,z,F)⟫

variable {w P C R J K W F X Y : M.Domain}

section Image
variable {N : Structure.{u}} (nz : N.Models ZFC)
variable (hw : M.IsOmega w) (power : M.IsPowerSetOf P w)
variable (grid : DyadicGrid_d pairs w K W) (book : TraceDecodeBook_d pairs w K J)
variable (pos : NativeRandomPoset_d pairs w P C R)
variable {G : M.Domain → Prop} (gen : Generic_d M C R C G)
variable (e : M.Domain → N.Domain) (inj : Function.Injective e)
variable (full : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
variable {x : N.Domain}
variable (prefread : ∀ q n t, G q → M.mem n w → M.MemberSubset t n →
    (∀ y, M.mem y q → CantorMass.Agree_d M n t y) →
    CantorMass.Agree_d N (e n) (e t) x)
variable (fn : M.IsSetFunctionFromTo pairs F W w)

include Z nz hw power grid book pos gen inj full prefread fn in
/-- A real selected by the actual checked read exists at every
actual internal index of the random real. -/
theorem random_grid_read_exists {i : M.Domain} (hi : M.mem i w) :
    ∃ z, N.mem z (e w) ∧ RandomGridRead_d N (e J) (e W) (e F) x (e i) z := by
  obtain_dep ⟨q,t,qG,ti,dec⟩ := native_random_prefix_dense Z hw power pos gen hi
  have agree := prefread q i t qG hi ti dec
  obtain_dep ⟨g,ig,⟨k,P',ik,pow,bij⟩,_⟩ := book i hi
  obtain_dep ⟨a,ak,ta⟩ := bij.1.1.2.2 t ((pow t).mpr ti)
  obtain_dep ⟨p,pair⟩ := pairs.total i a
  have pw := (grid.2.2 p).mpr ⟨i,hi,k,a,ik,ak,pair⟩
  obtain_dep ⟨z,zw,pz⟩ := fn.2.2 p pw
  have mem {a b} : N.mem (e a) (e b) ↔ M.mem a b := image_member_l e inj full
  have edge := image_entry_iff_l e inj full (KP.exists_pair kp) nz.1
  exact ⟨e z,mem.mpr zw,e t,e g,e a,e p,(subset_iff e inj full).mpr ti,agree,
    (edge _ _ _).mp ig,(edge _ _ _).mp ta,image_kpair_l e full pair,mem.mpr pw,(edge _ _ _).mp pz⟩

include Z nz hw power grid pos gen inj full prefread in
/-- Every actual output of the checked read has an actual ground
packet and one genuine generic finite-prefread decision; no new
finite subsets of old naturals are posited. -/
theorem random_grid_read_pull {i : M.Domain} (hi : M.mem i w) {z : N.Domain}
    (read : RandomGridRead_d N (e J) (e W) (e F) x (e i) z) :
    ∃ q t g b p v, G q ∧ M.MemberSubset t i ∧
      (∀ y, M.mem y q → CantorMass.Agree_d M i t y) ∧
      Entry_d M i g J ∧ Entry_d M t b g ∧ KPair_d M p i b ∧ M.mem p W ∧
      Entry_d M p v F ∧ e v = z := by
  obtain_dep ⟨t',g',a',p',ti',tx',ig',ta',pair',pw',pz'⟩ := read
  obtain_dep ⟨q,t,qG,ti,dec⟩ := native_random_prefix_dense Z hw power pos gen hi
  have agree := prefread q i t qG hi ti dec
  have same := trace_hit_unique_prefix nz ti' ((subset_iff e inj full).mpr ti) tx' agree
  subst t'
  obtain ⟨p,pW,rfl⟩ := (full W p').mp pw'
  obtain_dep ⟨j,jw,k,b,jk,bk,pair⟩ := (grid.2.2 p).mp pW
  obtain ⟨ei,ea⟩ := kpair_injective_l N (image_kpair_l e full pair) pair'
  have same := inj ei
  subst j
  subst a'
  obtain_dep ⟨j,g,ig,eq,rfl⟩ := image_entry_pull_l kp nz.1 e inj full ig'
  have eq := inj eq
  subst j
  have edge := image_entry_iff_l e inj full (KP.exists_pair kp) nz.1
  have tb := (edge _ _ _).mpr ta'
  obtain_dep ⟨p₀,v,pv,eq,ez⟩ := image_entry_pull_l kp nz.1 e inj full pz'
  have eq := inj eq
  subst p₀
  exact ⟨q,t,g,b,p,v,qG,ti,dec,ig,tb,pair,pW,pv,ez⟩

include nz hw power grid book pos gen inj full prefread in
/-- Beyond one actual checked cutoff, all selected values avoid a
specified ground set with dyadic-small preimage. -/
theorem random_grid_read_avoids (pre : DyadicPreimage_d M W F X Y)
    (small : DyadicSmall_d pairs w K W Y) :
    ∃ a, M.mem a w ∧ ∀ i, M.mem i w → ¬M.mem i a → ∀ z,
      RandomGridRead_d N (e J) (e W) (e F) x (e i) z → ¬N.mem z (e X) := by
  obtain_dep ⟨q,qG,a,aw,avoid⟩ := native_random_tail_dense Z hw power grid book pos small gen
  refine ⟨a,aw,?_⟩
  intro i hi late z read zx
  obtain_dep ⟨r,t,g,b,p,v,rG,ti,dec,ig,tb,pair,pW,pv,ev⟩ :=
    random_grid_read_pull Z nz hw power grid pos gen e inj full prefread hi read
  have mem {u v} : N.mem (e u) (e v) ↔ M.mem u v := image_member_l e inj full
  have vx := mem.mp (ev.symm ▸ zx)
  have py := (pre p).mpr ⟨pW,v,vx,pv⟩
  obtain_dep ⟨s,sG,sq,sr⟩ := gen.directed q r qG rG
  obtain_dep ⟨y,ys⟩ := native_random_nonempty Z pos hw (gen.proper s sG).1
  have yq := ((pos.2 s q).mp sq).2.2 y ys
  have yr := ((pos.2 s r).mp sr).2.2 y ys
  exact avoid y yq ⟨i,hi,late,t,g,b,p,ti,dec y yr,ig,tb,pair,py⟩

end Image

#print axioms random_grid_read_exists
#print axioms random_grid_read_pull
#print axioms random_grid_read_avoids
end Formalizations.MeetingMADNegativeInner