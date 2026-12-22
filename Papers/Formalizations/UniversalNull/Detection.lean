import Formalizations.UniversalNull.SaturatedFamily
import CanonicalNames

/-! The second mixture in the factor extension. One countable
translated family works for all old events. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Support
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {A B S z F G I U E W K u v : M.Domain}

variable {N O J H L C Y : M.Domain}

open InfinitaryCombinatorics.Formalizations.UniversalNull.Insertion
open InfinitaryCombinatorics.Formalizations.UniversalNull.Birth

variable (M : Structure.{u}) in
set_predicate Detected_d / detected_m (H a p G) in M :=
  ⟪p ∈ G ↔ ∃ h ∈ H, ∃ x ∈ G, entry_sat_l(a,x,h)⟫

section
variable (I₀ : kpair_convention_l.Interpretation M)
set_predicate Detection_d / detection_m () bound in M using I₀ :=
  ⟪∀ w A R B S z G U F b, Formula.satisfies_isOmega_iff(w) →
    BooleanZF.cba_sat_l(A,R,z) → BooleanZF.cba_sat_l(B,S,z) →
    action_sat_l(B,S,G,U) → localFamily_sat_l(A,R,B,S,z,U,F) →
    Formula.satisfies_cardinalLessOrEqual_iff(F,w) →
    Formula.satisfies_cardinalLessOrEqual_iff(G,w) →
    b ∈ B → ¬ Formula.satisfies_extensionalEq_iff_eq(b,z) →
    (∀ t ∈ B, entry_sat_l(t,b,S)) →
    ∃ H D V k g, Formula.satisfies_cardinalLessOrEqual_iff(H,w) ∧
      saturation_sat_l(A,B,F,G,H) ∧ positivePart_sat_l(B,S,z,D,V) ∧
      cond_order_sat_l(D,V,D) ∧ b ∈ D ∧ check_sat_l(b,H,k) ∧ gname_sat_l(D,b,g) ∧
      ∀ a ∈ A, ∃ p ∈ U, (∀ v ∈ U, entry_sat_l(p,v,S) ↔ entry_sat_l(a,v,R)) ∧
        join_sat_l(B,S,H,a,p) ∧ ∀ l m, check_sat_l(b,a,l) → check_sat_l(b,p,m) →
          force_all_anchor_sat_l[⟨detected_m (.bound 3) (.bound 2) (.bound 1) .newest,
            detected_m_freeClosed _ _ _ _ rfl rfl rfl rfl⟩] (rowₛ[g,m,l,k],D,V,D)⟫
end

theoremₛ detection_in_model (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    Detection_d pairs := by
  intro w A R B S z G U F b hw left right act family sf sg hb nz top
  obtain_dep ⟨H,small,sat⟩ := saturate Z hw act family sf sg
  obtain_dep ⟨D,V,part⟩ := positive_part Z B S z
  have O := part_order Z right (U := B) (fun _ h => h) part
  have bd := (part.1 b).mpr ⟨hb,nz⟩
  obtain_dep ⟨k,ck,nk,_⟩ := zf_check_l M zf bd H
  obtain_dep ⟨g,ng⟩ := gname_exists_l zf bd
  refine ⟨H,D,V,k,g,small,sat,part,O,bd,ck,ng,?_⟩
  obtain_dep ⟨r,fn,law⟩ := family_law Z A R B S z G U F left right act family
  intro a ha
  obtain_dep ⟨e,_,ae⟩ := fn.2.2 a ha
  obtain_dep ⟨first,p,mix⟩ := law a e ae
  have joined := saturated_join Z right act family sat first mix
  refine ⟨p,mix.1,mix.2.2.2,joined,?_⟩
  obtain_dep ⟨C,cut,sup⟩ := joined
  have sub : M.MemberSubset C B := by
    intro t ht
    obtain_dep ⟨h,hh,at'⟩ := (cut t).mp ht
    exact (sat.1 h hh).1.output_mem_of_pairMember at'
  intro l m cl cm d hd ne
  have name {v s} (c : Check_d M b v s) := check_name_l M (check_range_l M zf) bd c
  let ρ : Env M 4 := ⟨Surface.sp_cons g (Surface.sp_cons m (Surface.sp_cons l
    (Surface.sp_cons k Fin.elim0))),fun _ => D⟩
  apply forces_countable_l O zf enum onto (detected_m (.bound 3) (.bound 2) (.bound 1) .newest)
    (detected_m_freeClosed _ _ _ _ rfl rfl rfl rfl) ρ
    (Fin.cases ng.1 (Fin.cases (name cm) (Fin.cases (name cl)
      (Fin.cases nk (fun i => Fin.elim0 i))))) hd ne
  intro Ω gen gd ξ val
  have gb := lift_hit Z right part gen gd hb (top d ((part.1 d).mp hd).1)
  obtain_dep ⟨j,chk,full,inj⟩ := check_map_l O zf gen gb
  have ez := preserves_zfc_l O Z gen
  let N := extension_l M zf D V D Ω
  have edge := image_entry_iff_l j inj full (KP.exists_pair kp) ez.1
  have read := gname_value_l zf O gen ng (val 0) j chk
  have hp : ξ.bound 1 = j p := qval_unique_l (val 1) (chk p m cm)
  have ha' : ξ.bound 2 = j a := qval_unique_l (val 2) (chk a l cl)
  have hh : ξ.bound 3 = j H := qval_unique_l (val 3) (chk H k ck)
  apply (detected_sat_l N ez.1 ξ (.bound 3) (.bound 2) (.bound 1) .newest).mpr
  change Detected_d N (ξ.bound 3) (ξ.bound 2) (ξ.bound 1) (ξ.bound 0)
  rw [hp,ha',hh]
  have hit : N.mem (j p) (ξ.bound 0) ↔ Ω p := (read (j p)).trans
    ⟨fun ⟨_,h,e⟩ => inj e ▸ h,fun h => ⟨p,h,rfl⟩⟩
  apply (hit.trans (hit_join Z right part gen sub sup)).trans
  constructor
  · rintro ⟨t,gt,tc⟩
    obtain_dep ⟨h,hH,at'⟩ := (cut t).mp tc
    exact ⟨j h,(full H _).mpr ⟨h,hH,rfl⟩,j t,(read _).mpr ⟨t,gt,rfl⟩,(edge a t h).mp at'⟩
  rintro ⟨h,hH,t,gt,at'⟩
  obtain ⟨f,hf,rfl⟩ := (full H h).mp hH
  obtain_dep ⟨x,gx,rfl⟩ := (read t).mp gt
  exact ⟨x,gx,(cut x).mpr ⟨f,hf,(edge a x f).mpr at'⟩⟩

def detection : Sentence := ⟨detection_m,detection_m_freeClosed⟩

theoremₛ derives_detection : Derives ZFC detection := by
  apply Values.derive_on_countable_grounds
  intro N C enum onto η
  let I₀ := kpair_interpretation_l N C.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l C)))
  exact (detection_sat_l I₀ C.1 η).mpr (detection_in_model C enum onto)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Support
