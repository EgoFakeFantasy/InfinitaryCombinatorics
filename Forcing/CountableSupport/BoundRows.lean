import BoundWitnesses
import BoundCutoff

/-! Prefix witnesses and bounded domains at a finite support direct limit. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace WeakBounding
open YesMetaZFC.SetTheory.Combinatorics
variable {w X N b B R D V F K H G L p f g k n δ γ α : M.Domain}

variable {U : M.Domain → Prop}
local_alias "cut" => fun p => M.mem p B ∧ U p
local_alias "early" => extension_l M zf B R B (fun p => M.mem p B ∧ U p)

/-- Pull back the escape found in the prefix to a ground element.
The function bounding the certified subfamily need not come from the
ground, so only the comparison between two checked graphs is reflected. -/
theoremₛ Witnesses.escape_at (hw : M.IsOmega w)
    (st : Row_stage_d M α B R b) (gen : Generic_d M B R B cut)
    (family : ∀ g, M.mem g X → M.IsSetFunctionFromTo pairs g w w)
    (before : UnboundedAt Z w X b B R cut) (table : Witnesses M w X H U)
    (hk : M.mem k w) :
    ∃ x, M.mem x X ∧ ∀ g, M.mem g X →
      (∃ p, U p ∧ M.mem p B ∧ Bounding.Mark_d M H g k p) → ¬ LeStar M w x g := by
  obtain_dep ⟨p,hp⟩ := gen.inhabited
  have gb := gen.upward p b hp st.base (st.top p (gen.proper p hp).1)
  obtain_dep ⟨e,chk,all,inj⟩ := check_map_l st.order zf gen gb
  have ez := preserves_zfc_l st.order Z gen
  have nat := image_omega_l (hEN := ez.1) e inj all zf
    (internal_foundation_l st.order zf gen) hw
    (fun Y => KP.difference_exists_d (ZF.modelsKP (ZFC.models_zf_l ez)) Y (e w))
  obtain_dep ⟨τ,name⟩ := gname_exists_l zf st.base
  obtain_dep ⟨G,gv⟩ := name_value_l (R := R) (z := B) (U := cut) name.1
  have filter := gname_value_l zf st.order gen name gv e chk
  have mem {a c} : e a ∈ e c ↔ M.mem a c := image_member_l e inj all
  have edge := image_entry_iff_l e inj all (KP.exists_pair kp) ez.1
  have ub := (unbounded_at_iff Z st.base ez e chk).mp before
  obtain_dep ⟨u,hu,test⟩ := escape ez nat ub (H := e H) (G := G) (B := e B) (mem.mpr hk) (by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := (all w y).mp hy
    obtain_dep ⟨a,ha,bound⟩ := table.bounded i hi
    refine ⟨e a,mem.mpr ha,?_⟩
    intro t ht cert ki v iv
    obtain ⟨g,hg,rfl⟩ := (all X t).mp ht
    obtain_dep ⟨q,hq,_,mark⟩ := (certified_iff Z ez e inj all filter).mp cert
    obtain_dep ⟨x,_,ix⟩ := (family g hg).2.2 i hi
    rw [(ub.1 _ ht).1.2 _ _ _ iv ((edge _ _ _).mp ix)]
    exact (bound g hg k (mem.mp ki) q hq.2 mark x ix).imp (congrArg e) mem.mpr)
  obtain ⟨x,hx,rfl⟩ := (all X u).mp hu
  refine ⟨x,hx,?_⟩
  rintro g hg ⟨q,uq,hq,mark⟩ le
  exact test _ (mem.mpr hg) ((certified_iff Z ez e inj all filter).mpr
    ⟨q,⟨hq,uq⟩,hq,mark⟩) ((leStar_iff Z ez e inj all (family x hx) (family g hg)).mpr le)

/-- Every condition occurs in one of the rows in any cofinal range.
The finite support bound uses the *internal* cardinal of the domain. -/
theoremₛ in_row (sys : Row_system_d pairs δ F K b) (support : Row_system_supp_d pairs false w F)
    (cf : M.IsCofinality pairs w γ) (sub : M.MemberSubset L γ) (sup : M.IsUnionOf γ L)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (hp : M.mem p D) :
    ∃ α, M.mem α L ∧ ∃ B, Entry_d M α B F ∧ M.mem p B := by
  obtain_dep ⟨C,coord,⟨m,hm,size⟩⟩ := support γ D hd p hp
  have row := (sys.stages γ D V hd hv).rows p hp
  have dom : M.MemberSubset C γ := by
    intro i hi
    obtain_dep ⟨s,is⟩ := (coord i).mp hi
    exact row.domain i s is
  obtain_dep ⟨β,hβ,bound⟩ := (ZF.small_subset_bounded_l pairs zf cf dom hm size).exists_bound
  obtain_dep ⟨α,hα,lt⟩ := (sup β).mp hβ
  obtain_dep ⟨_,seq⟩ := cf.hasCofinalSequence
  have ord := seq.isLimitOrdinal.1
  have inc := ord.transitive.memberSubset (sub α hα)
  have small : M.MemberSubset C α := fun i hi =>
    (bound i hi).elim (fun eq => eq.symm ▸ lt)
      (fun h => (ord.mem (sub α hα)).transitive β lt i h)
  obtain_dep ⟨B,R,hb,hr⟩ := prefix_rows Z sys hd (sub α hα)
  have link := sys.links α γ B R D V hb hr hd hv inc
  obtain_dep ⟨q,hq,rest⟩ := link.restrict p hp
  have self : M.IsRestrictionOf pairs p p α :=
    ⟨row.graph,fun i t => ⟨fun hit => ⟨small i ((coord i).mpr ⟨t,hit⟩),hit⟩,And.right⟩⟩
  have eq : q = p := entry_ext_l M zf.1 rest.1 self.1
    (fun i t => (rest.2 i t).trans (self.2 i t).symm)
  exact ⟨α,hα,B,hb,eq ▸ hq⟩

end WeakBounding


end InfinitaryCombinatorics.CountableSupport
