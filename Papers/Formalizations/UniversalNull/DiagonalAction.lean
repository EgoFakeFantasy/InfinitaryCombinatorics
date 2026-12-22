import Formalizations.UniversalNull.DiagonalName

/-! Lift a ground homeomorphism with a two-way dyadic bound together
with a first-stage automorphism. The random order is computed after forcing. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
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

open InfinitaryCombinatorics.Formalizations.UniversalNull.Insertion
open Guardrail.Prediction
open YesMetaZFC.SetTheory.Internal

variable {Q f' g' : M.Domain}
variable {A' T' t' s' q' : M.Domain}
variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)
  (ord : Cond_order_d M B R B)
local_alias "Ext" => extension_l M zf B R B
variable (top : ∀ p, M.mem p B → ent p b R) (names : FactorNames_d M B R A T t)

include Z ord enum onto names in
theoremₛ spatial_motion (named : NamedSpatial_d M B R A T u H) : FibreAut_d M B R A T H := by
  refine ⟨named.2.1,?_⟩
  intro p hp ne
  let ρ : Env M 3 := ⟨Surface.sp_cons H (Surface.sp_cons T (Surface.sp_cons A Fin.elim0)),fun _ => B⟩
  have env : ∀ i, Name_d M B (ρ.bound i) := Fin.cases named.2.1
    (Fin.cases names.2.1 (Fin.cases names.1 (fun i => Fin.elim0 i)))
  apply forces_countable_l ord zf enum onto (aut_m (.bound 2) (.bound 1) (.bound 2) .newest)
    (aut_m_freeClosed _ _ _ _ rfl rfl rfl rfl) ρ env hp ne
  intro Ω gen _ ξ val
  obtain_dep ⟨_,vu⟩ := name_value_l (R := R) (z := B) (U := Ω) named.1
  exact (aut_sat_l (preserves_zfc_l ord Z gen).1 ξ (.bound 2) (.bound 1) (.bound 2) .newest).mpr
    (spatial_value Z ord named gen (val 2) (val 1) vu (val 0)).1

variable (K₀ : kpair_convention_l.Interpretation M) in
set_predicate SpatialLift_d / spatialLift_m () bound in M using K₀ :=
  ⟪∀ w P f r B R b A T t W C S D V z g,
    Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isPowerSet_iff(P,w) →
    admissible_sat_l(w,P,f,r) → cond_order_sat_l(B,R,B) → b ∈ B →
    (∀ p ∈ B, entry_sat_l(p,b,R)) → factorNames_sat_l(B,R,A,T,t) →
    name_pool_sat_l(B,A,t,W) → two_step_sat_l(B,R,B,b,A,T,W,C,S) →
    cond_order_sat_l(C,S,C) → Forest.regular_sat_l(C,S,D,V,z) → aut_sat_l(B,R,B,g) →
    ∃ u H h, check_sat_l(b,f,u) ∧ norm_name_sat_l(B,R,B,H,H) ∧
      namedSpatial_sat_l(B,R,A,T,u,H) ∧ fibreAut_sat_l(B,R,A,T,H) ∧
      diagonal_sat_l(B,R,C,g,H,D,V,h)⟫

include enum onto in
theoremₛ spatialLift_in_model : SpatialLift_d pairs := by
  intro w P f r B R b A T t W C S D V z g hw py a ord hb top names pool step big reg aut
  obtain_dep ⟨u,H,cu,norm,named⟩ := spatial_name Z enum onto ord top names hw py a hb
  have motion := spatial_motion Z enum onto ord names named
  obtain_dep ⟨h,act⟩ := diagonal_lift Z enum onto ord top names pool step aut motion big reg
  exact ⟨u,H,h,cu,norm,named,motion,act⟩

def spatialLift : Sentence := ⟨spatialLift_m,spatialLift_m_freeClosed⟩

theoremₛ derives_spatialLift : Derives ZFC spatialLift := by
  apply Values.derive_on_countable_grounds
  intro N z enum onto η
  let I₀ := kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z)))
  exact (spatialLift_sat_l I₀ z.1 (ZFC.models_zf_l z) η).mpr (spatialLift_in_model z enum onto)

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
