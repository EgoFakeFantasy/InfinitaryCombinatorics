import InfinitaryCombinatorics.InnerModel.Lists.PredicatePower
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSmallRelation

/-! # Limit cardinals above the support in J[A]

Calculate in J[A], where a cardinal below μ can be much larger than
its cardinality in the ambient universe. For each a < μ take a common
upper bound for the sizes of a and the support and then its internal
Hartogs number t < μ. The internal power of a is contained in J_t[A].
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Ideal
universe u
variable {M : Structure.{u}}


section
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {w μ A i : M.Domain}

theoremₛ powers_of_limit (hw : M.IsOmega w) (wm : M.mem w μ) (mo : M.IsOrdinal μ)
    (im : M.mem i μ) (rel : M.IsSetRelationOn I A i)
    (all : ∀ x, Ja_member_d A x)
    (lim : ∀ b, M.mem b μ → ∃ t, M.mem t μ ∧ M.IsHartogsNumber I t b) :
    M.IsStrongLimitCardinal I μ := by
  apply ZF.strong_limit_of_powers_l I Z mo
  intro a am P pow
  obtain_dep ⟨b,bm,inf,ab,ib⟩ := ZF.common_cardinal_l I Z mo wm am im
  obtain_dep ⟨t,tm,next⟩ := lim b bm
  have wt := (next.2 w (hw.isOrdinal k)).mpr inf.2
  have at' := (next.2 a (mo.mem am)).mpr ab
  have it := (next.2 i (mo.mem im)).mpr ib
  have ct := next.isCardinal Z I
  have ft : M.IsInfiniteCardinal I w t :=
    ⟨ct,ZF.exists_inclusionInjection Z I (ct.1.transitive w wt)⟩
  obtain_dep ⟨Y,lev⟩ := ja_value_exists_l K A t
  have ay := ja_value_ordinals_l K ct.1 lev a at'
  have sub : M.MemberSubset P Y := fun X xp =>
    (all X).bounded_subset_l Z hw wt ct lev it rel ay ((pow X).mp xp)
  obtain_dep ⟨_,inj⟩ := ZF.exists_inclusionInjection Z I sub
  obtain_dep ⟨_,size⟩ := ja_cardinal_bound_l Z hw ft ct.1 lev
    (ZF.exists_inclusionInjection Z I (fun _ h => h))
  exact ⟨t,tm,ZF.exists_compositionInjection Z I inj size⟩

theoremₛ predicate_strong (hw : M.IsOmega w) (wm : M.mem w μ)
    (card : M.IsCardinal I μ) (im : M.mem i μ) (rel : M.IsSetRelationOn I A i)
    (lim : PredicateLimit k A μ) : PredicateStrong k A μ := by
  let N := ja_model_l Z A
  let W := ja_model_zf_l Z A
  let l := ZF.modelsKP W
  let emb := (Subtype.val : N.Domain → M.Domain)
  have j := (ja_class_l Z A).inner_l
  let t : N.Domain := ⟨μ,ja_member_ordinal_l Z A card.1⟩
  let b : N.Domain := ⟨i,ja_member_ordinal_l Z A (card.1.mem im)⟩
  let a : N.Domain := ⟨A,ja_relation_self_l Z (card.1.mem im) rel⟩
  obtainₛ o,ho := ⟪ωₛ[N]⟫ via W
  have eq : o.val = w := KP.kp_omega_image_eq_l l k emb j.inj j.full ho hw
  have ot : N.mem o t := show M.mem o.val μ from eq.symm ▸ wm
  apply (predicateStrong_iff Z A (μ := t) card).mpr
  exact powers_of_limit W ho ot
    ((KP.kp_ord_image_l l k emb j.inj j.full (a := t)).mpr card.1)
    (show N.mem b t from im) (predicate_relation Z A (i := b) a rel)
    (predicate_universe Z A a.property) ((predicateLimit_iff Z A (μ := t)).mp lim)

end

end InfinitaryCombinatorics.DoddJensen.Guessing
