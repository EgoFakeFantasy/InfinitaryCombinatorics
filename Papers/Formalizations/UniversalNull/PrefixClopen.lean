import Formalizations.UniversalNull.RandomSampling
import Formalizations.UniversalNull.PrefixRuns

/-! Restrict the ground random completion to its clopen elements.
Their representatives are unique even before quotienting by null sets.
This supplies the evaluation relation used by the tail tests. -/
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


open InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
variable {A₁ S₁ A₂ S₂ z₂ H₁ H₂ D₂ V₂ q₁ W₁ W₂ W₃ G₁ R₁ ψ : M.Domain}

variable (K₀ : kpair_convention_l.Interpretation M) in
set_predicate ClopenLink_d / clopenLink_m (w P D₂ L H₂) in M using K₀ :=
  ⟪∀ U v, entry_sat_l(U,v,H₂) ↔ ∃ X, entry_sat_l(X,v,L) ∧ represents_sat_l(w,P,D₂,X,U)⟫

theoremₛ clopen_link (hw : M.IsOmega w) (power : pow P w) (random : Full_d pairs w P D₂ V₂)
    (reg : Regular_d M D₂ V₂ A₂ S₂ z₂) (map : ClopenMap_d pairs w P A z A₁ S₁ H₁ L) :
    ∃ H₂, ClopenLink_d pairs w P D₂ L H₂ := by
  obtainₛ Q,un := ⟪A₂ ∪ A₁⟫
  obtainₛ H₂,rel,graph := ⟪U,v ∈ Q | ∃ X, entry_sat_l(X,v,L) ∧ represents_sat_l(w,P,D₂,X,U)⟫ using pairs
  refine ⟨H₂,?_⟩
  intro U v
  refine (graph U v).trans ⟨fun h => h.2.2,?_⟩
  rintro ⟨X,xv,xu⟩
  obtain ⟨cl,hv,_⟩ := map.2 X v xv
  have op := represents_open Z hw random (meas_open Z hw power (open_of_clopen cl)) xu
  exact ⟨(un U).mpr (.inl ((reg.1 U).mpr op)),(un v).mpr (.inr hv),X,xv,xu⟩

theoremₛ clopen_exact (hw : M.IsOmega w) (power : pow P w) (random : Full_d pairs w P D₂ V₂)
    (cx : Clopen_d M w P X) (cy : Clopen_d M w P Y)
    (xu : Represents_d pairs w P D₂ X U) (yu : Represents_d pairs w P D₂ Y U) : X = Y := by
  have incl {A B} (ca : Clopen_d M w P A) (cb : Clopen_d M w P B)
      (au : Represents_d pairs w P D₂ A U) (bu : Represents_d pairs w P D₂ B U) :
      M.MemberSubset A B := by
    obtainₛ C,cut := ⟪x ∈ A | x ∉ B⟫
    have le := (represents_order Z hw random (meas_open Z hw power (open_of_clopen ca))
      au bu).mp (fun _ h => h)
    have small := (almost_null Z ca.1 cut).mp le
    intro x hx
    exact Classical.byContradiction fun no => event_positive Z hw power
      (clopen_diff Z hw ca cb cut) ⟨x,(cut x).mpr ⟨hx,no⟩⟩ small
  exact Z.1.eq_of_same_members X Y fun x => ⟨incl cx cy xu yu x,incl cy cx yu xu x⟩

theoremₛ read_link (hw : M.IsOmega w) (power : pow P w) (random : Full_d pairs w P D₂ V₂)
    (map : ClopenMap_d pairs w P A z A₁ S₁ H₁ L) (lk : ClopenLink_d pairs w P D₂ L H₂)
    (cx : Clopen_d M w P X) (xu : Represents_d pairs w P D₂ X U) :
    ent U v H₂ ↔ ent X v L := by
  refine (lk U v).trans ⟨?_,fun h => ⟨X,h,xu⟩⟩
  rintro ⟨Y,yv,yu⟩
  exact (clopen_exact Z hw power random (map.2 Y v yv).1 cx yu xu) ▸ yv

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
