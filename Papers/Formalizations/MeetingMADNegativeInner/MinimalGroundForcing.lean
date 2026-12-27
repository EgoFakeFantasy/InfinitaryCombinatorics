import Formalizations.MeetingMADNegativeInner.MinimalGround

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.Model.Forcing.Internal

namespace Formalizations.MeetingMADNegativeInner

noncomputable section

/-- The actual forcing extension of a counted well-founded ZFC world has the
same external ordinal height. No preservation of the measurable formula is
assumed: it follows separately by minimality. -/
theorem extension_same_height (W : WFWorld)
    {B R z : W.M.Domain} {G : W.M.Domain → Prop}
    (O : Cond_order_d W.M B R z)
    (hG : Generic_d W.M B R z G) :
    ∃ V : WFWorld,
      V.M = extension_l W.M (ZFC.models_zf_l W.zfc) B R z G ∧
      height V = height W := by
  let Z := ZFC.models_zf_l W.zfc
  let E := extension_l W.M Z B R z G
  obtain ⟨b,hb⟩ := hG.inhabited
  obtain ⟨e,hv,he,hi,ho⟩ := check_map_ordinals_l O Z hG hb
  have wf : WellFounded E.mem :=
    extension_wellFounded_l O Z hG (hG.proper b hb).1 e hv he hi W.wf
  have ne : Nonempty W.M.Domain := W.M.nonempty
  letI := W.count
  obtain ⟨s,hs⟩ := exists_surjective_nat W.M.Domain
  obtain ⟨s',hs'⟩ := extension_countable_l (B := B) (R := R) (z := z) (G := G) Z s hs
  let V : WFWorld := ⟨E, preserves_zfc_l O W.zfc hG, wf,
    (Function.injective_surjInv hs').countable⟩
  have im : Im_d (N := W.M) (M := V.M) e :=
    ⟨hi, he, fun a ha => by
      obtain ⟨x,_,hx⟩ := (ho a).mp ha
      exact ⟨x,hx⟩⟩
  exact ⟨V, rfl, (height_eq_of_embedding W V e im).symm⟩

/-- Every actual set-generic extension of a minimum-height world has no
inner model with a measurable, using the exact library inner-model predicate. -/
theorem minimal_extension_no_inner_measurable (W : WFWorld)
    (minimal : ∀ V : WFWorld, height W ≤ height V)
    {B R z : W.M.Domain} {G : W.M.Domain → Prop}
    (O : Cond_order_d W.M B R z)
    (hG : Generic_d W.M B R z G) :
    ¬ Im_measurable_d (ZFC.models_zf_l (preserves_zfc_l O W.zfc hG)) := by
  obtain ⟨V, e, h⟩ := extension_same_height W O hG
  have no := no_inner_measurable_of_minimal V (fun U => h.le.trans (minimal U))
  -- The library ZF proofs are subsingleton, so model equality transports the
  -- statement without changing any predicate.
  have transfer {M N : Structure.{1}} (eq : M = N)
      (zM : M.Models ZF) (zN : N.Models ZF) :
      Im_measurable_d zM ↔ Im_measurable_d zN := by
    subst N
    rfl
  exact fun bad => no ((transfer e (ZFC.models_zf_l V.zfc) _).mpr bad)

/-- Native well-founded model form. This is deliberately not labeled a
syntactic Con(ZFC) relative-consistency theorem. -/
theorem exists_l_ground_preserving_no_inner_measurable :
    ∃ W : WFWorld, W.M.SatisfiesSentence Axioms.vl_axiom ∧
      ¬ Im_measurable_d (ZFC.models_zf_l W.zfc) ∧
      ∀ {B R z : W.M.Domain} {G : W.M.Domain → Prop}
        (O : Cond_order_d W.M B R z) (hG : Generic_d W.M B R z G),
        ¬ Im_measurable_d (ZFC.models_zf_l (preserves_zfc_l O W.zfc hG)) := by
  obtain ⟨W,vl,min⟩ := exists_minimal_constructible_world
  exact ⟨W,vl,no_inner_measurable_of_minimal W min,
    fun O hG => minimal_extension_no_inner_measurable W min O hG⟩

#print axioms exists_l_ground_preserving_no_inner_measurable
#print axioms minimal_extension_no_inner_measurable
#print axioms extension_same_height
#print axioms exists_minimal_constructible_world
#print axioms no_inner_measurable_of_minimal
#print axioms measurable_has_lower_world

end

end Formalizations.MeetingMADNegativeInner

