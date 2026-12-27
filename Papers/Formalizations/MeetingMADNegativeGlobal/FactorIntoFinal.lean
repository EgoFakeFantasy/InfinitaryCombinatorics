import Formalizations.MeetingMADNegativeGlobal.GenericEmbedding
import FactorAt

/-! The actual successor factor determined by a literal row transition
embeds into the final iteration extension with all earlier objects and
its actual accepted set preserved. This is the arbitrary-model descent
needed after a diamond-reflected rich factor. -/
namespace Formalizations.MeetingMADNegativeGlobal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport

universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
variable {α B R b A T t C S D V : M.Domain} {U : M.Domain → Prop}
local_alias "earlier" => extension_l M zf B R B (fun p => M.mem p B ∧ U p)
local_alias "later" => extension_l M zf D V D U

/-- No CTM or external name-rank assumption is used. The actual
factor's second generic is the set represented by the final extension
and its quotient embeds fully, commuting with every checked object. -/
theorem factor_extension_into_final
    (O : Cond_order_d M B R B) (L : Cond_order_d M C S C)
    (last : Cond_order_d M D V D) (lastGen : Generic_d M D V D U)
    (link : Row_link_d pairs α B R C S) (step : Row_next_d M α B R b A T t C S)
    (pre : Forces_d M B R B (preord_m .newest (.bound 1)) (ord_env_l M A T) b)
    {j k} (h : PrefixMap Z B R D V U j) (g : PrefixMap Z C S D V U k)
    {Q J : (earlier).Domain}
    (va : Qval_d M B R B (fun p => M.mem p B ∧ U p) A Q)
    (vt : Qval_d M B R B (fun p => M.mem p B ∧ U p) T J)
    (factorOrder : Cond_order_d (earlier) Q J Q) :
    ∃ H : (later).Domain, (later).MemberSubset H (j Q) ∧
      ∃ small : Generic_d (earlier) Q J Q (fun q => (later).mem (j q) H),
        let F := extension_l (earlier) (ZFC.models_zf_l h.zfc) Q J Q
          (fun q => (later).mem (j q) H)
        ∃ f : F.Domain → (later).Domain, Function.Injective f ∧
          (∀ a y, (later).mem y (f a) ↔ ∃ c, F.mem c a ∧ f c=y) ∧
          (∀ a x, Gval_d (earlier) Q J Q (fun q => (later).mem (j q) H) a x → f x=j a) ∧
          ∃ ground : (earlier).Domain → F.Domain,
            (∀ a, Gval_d (earlier) Q J Q (fun q => (later).mem (j q) H) a (ground a)) ∧
            ∃ accepted : F.Domain, f accepted=H ∧
              ∀ x, F.mem x accepted ↔ ∃ p, (later).mem (j p) H ∧ ground p=x := by
  obtain ⟨H,sub,small⟩ := lift_generic Z O L link step pre h g va vt
  let Z₀ := ZFC.models_zf_l h.zfc
  let Z₁ := preserves_zf_l last zf lastGen
  let G₂ : (earlier).Domain → Prop := fun q => (later).mem (j q) H
  have hits q : G₂ q ↔ (later).mem (j q) H := Iff.rfl
  obtain ⟨f,fi,full,comm⟩ := generic_full_embedding Z₀ Z₁ factorOrder small
    j h.injective h.full hits sub
  obtain ⟨p,hp⟩ := small.inhabited
  obtain ⟨ground,checks,_,_⟩ := check_map_l factorOrder Z₀ small hp
  have gv a := (gval_check_map_l factorOrder Z₀ small hp ground checks a (ground a)).mpr rfl
  obtain ⟨accepted,members,_⟩ := Generic_d.value_set_l Z₀ factorOrder small ground gv
  have matchH : f accepted=H := accepted_set_image Z₀ j Z₁ full comm ground gv members h.full hits sub
  exact ⟨H,sub,small,f,fi,full,comm,ground,gv,accepted,matchH,members⟩

#print axioms factor_extension_into_final
end Formalizations.MeetingMADNegativeGlobal
