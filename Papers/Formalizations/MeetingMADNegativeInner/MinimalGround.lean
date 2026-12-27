import Mathlib.SetTheory.Ordinal.Basic
import YesMetaZFC.Model.SetTheory.CountableGround
import YesMetaZFC.SetTheory.InnerModel.MeasurableClass
import YesMetaZFC.Model.SetTheory.Reflection.ZfcTransfer
import YesMetaZFC.SetTheory.InnerModel.Jensen.ZF.Choice
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.WoodinTypeStep
import YesMetaZFC.Model.Forcing.Ground.Ordinals
import YesMetaZFC.Model.Forcing.Extension.Choice

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.LargeCardinal
open Cardinal Ordinal

namespace Formalizations.MeetingMADNegativeInner

noncomputable section

/-- Actual externally well-founded countable model; not an internal consistency claim. -/
structure WFWorld where
  M : Structure.{1}
  zfc : M.Models ZFC
  wf : WellFounded M.mem
  count : Countable M.Domain

def OrdCarrier (M : Structure.{1}) := {x : M.Domain // M.IsOrdinal x}

def ordRel (M : Structure.{1}) (x y : OrdCarrier M) : Prop :=
  M.mem x.val y.val

instance (W : WFWorld) : IsWellOrder (OrdCarrier W.M) (ordRel W.M) where
  toTrichotomous := ⟨by
    intro a b h1 h2
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP (ZFC.models_zf_l W.zfc))
      a.property b.property with h | h | h
    · exact Subtype.ext h
    · exact (h1 h).elim
    · exact (h2 h).elim⟩
  wf := InvImage.wf Subtype.val W.wf

def height (W : WFWorld) : Ordinal.{1} := Ordinal.type (ordRel W.M)

theorem wfWorld_nonempty : Nonempty WFWorld := by
  obtain ⟨M, zfc, wf, e, onto⟩ := countable_ground_l
  exact ⟨⟨M, zfc, wf, (Function.injective_surjInv onto).countable⟩⟩

theorem exists_minimal_world :
    ∃ W : WFWorld, ∀ V : WFWorld, height W ≤ height V := by
  obtain ⟨V⟩ := wfWorld_nonempty
  obtain ⟨a, ha, hmin⟩ := wellFounded_lt.has_min
    (Set.range height) ⟨height V, ⟨V, rfl⟩⟩
  obtain ⟨W, rfl⟩ := ha
  exact ⟨W, fun V => le_of_not_gt (fun h => hmin _ ⟨V, rfl⟩ h)⟩

/-- An actual transitive full embedding preserving all ordinal objects has equal height. -/
theorem height_eq_of_embedding (V W : WFWorld)
    (e : V.M.Domain → W.M.Domain) (h : Im_d (M := W.M) (N := V.M) e) :
    height V = height W := by
  have ord (a : V.M.Domain) : V.M.IsOrdinal a ↔ W.M.IsOrdinal (e a) := KP.kp_ord_image_l (ZF.modelsKP (ZFC.models_zf_l V.zfc))
    (ZF.modelsKP (ZFC.models_zf_l W.zfc)) e h.inj h.full
  let f : OrdCarrier V.M → OrdCarrier W.M := fun a => ⟨e a.val, (ord a.val).mp a.property⟩
  have bij : Function.Bijective f := ⟨by
    intro a b he
    exact Subtype.ext (h.inj (congrArg Subtype.val he)), by
    intro b
    obtain ⟨a, he⟩ := h.ord b.val b.property
    have oa : V.M.IsOrdinal a := (ord a).mpr (he.symm ▸ b.property)
    exact ⟨⟨a, oa⟩, Subtype.ext he⟩⟩
  let E : ordRel V.M ≃r ordRel W.M := ⟨Equiv.ofBijective f bij, h.mem_l⟩
  exact E.ordinalType_congr


/-- Any transitive image submodel of a well-founded countable world is itself such a world. -/
def imageWorld (W : WFWorld) (N : Structure.{1}) (nz : N.Models ZFC)
    (e : N.Domain → W.M.Domain) (hinj : Function.Injective e)
    (hmem : ∀ {a b}, W.M.mem (e a) (e b) ↔ N.mem a b) : WFWorld where
  M := N
  zfc := nz
  wf := Subrelation.wf (fun h => hmem.mpr h) (InvImage.wf e W.wf)
  count := by
    letI := W.count
    exact hinj.countable

/-- Inaccessible rank models have strictly smaller actual ordinal height. -/
theorem measurable_has_lower_world (W : WFWorld)
    (κ : W.M.Domain)
    (hm : Measurable_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l W.zfc))) κ) :
    ∃ V : WFWorld, height V < height W := by
  let Z := ZFC.models_zf_l W.zfc
  let K := ZF.modelsKP Z
  let I := kp_pair_l K
  have hr := hm.regular_l I Z
  have hs := hm.strong_limit_l I W.zfc
  obtain ⟨card, om, U, hω, hωκ, _, _, _⟩ := hm
  obtain ⟨X, hX⟩ := ZF.v_exists_l I Z card.1
  have tr := v_transitive_l I hX
  let nx : Nonempty {x // W.M.mem x X} := ⟨⟨om, ZF.v_ordinal_mem_l I Z hX hωκ⟩⟩
  let N := rt_model_l X nx
  have nz : N.Models ZFC :=
    (sc_v_bound_l W.zfc hω hωκ hr hs hX).models_l K tr
      (fun _ hD _ hsub => v_subset_mem_l I hX hD hsub) nx
      (zc_v_base_l W.zfc hω hr.isLimitOrdinal hωκ hX nx)
  let e : N.Domain → W.M.Domain := Subtype.val
  have ei : Function.Injective e := Subtype.val_injective
  have full : ∀ a y, W.M.mem y (e a) ↔ ∃ x, N.mem x a ∧ e x = y := by
    intro a y
    exact ⟨fun h => ⟨⟨y, tr a.val a.property y h⟩, h, rfl⟩,
      fun ⟨x, hx, he⟩ => he ▸ hx⟩
  let V := imageWorld W N nz e ei Iff.rfl
  have ord (a : N.Domain) : N.IsOrdinal a ↔ W.M.IsOrdinal (e a) :=
    KP.kp_ord_image_l (ZF.modelsKP (ZFC.models_zf_l nz)) K e ei full
  let f : OrdCarrier V.M → OrdCarrier W.M :=
    fun a => ⟨e a.val, (ord a.val).mp a.property⟩
  let emb : ordRel V.M ↪r ordRel W.M :=
    ⟨⟨f, by
      intro a b hh
      apply Subtype.ext
      apply ei
      exact congrArg (fun z : OrdCarrier W.M => z.val) hh⟩, Iff.rfl⟩
  let seg : PrincipalSeg (ordRel V.M) (ordRel W.M) := ⟨emb, ⟨κ, card.1⟩, by
    intro b
    constructor
    · rintro ⟨a, rfl⟩
      exact ZF.v_ordinal_height_l Z hX ((ord a.val).mp a.property) a.val.property
    · intro hb
      let a : N.Domain := ⟨b.val, ZF.v_ordinal_mem_l I Z hX hb⟩
      exact ⟨⟨a, (ord a).mpr b.property⟩, Subtype.ext rfl⟩⟩
  exact ⟨V, seg.ordinal_type_lt⟩

/-- Minimal ordinal height excludes any actual inner model with a measurable. -/
theorem no_inner_measurable_of_minimal (W : WFWorld)
    (min : ∀ V : WFWorld, height W ≤ height V) :
    ¬ Im_measurable_d (ZFC.models_zf_l W.zfc) := by
  rintro ⟨N, e, nz, hclass, κ, hm⟩
  let h := hclass.inner_l
  let V := imageWorld W N nz e h.inj h.mem_l
  have eq : height V = height W := height_eq_of_embedding V W e h
  obtain ⟨U, hU⟩ := measurable_has_lower_world V κ hm
  exact (not_lt_of_ge (min U)) (hU.trans_eq eq)

/-- Passing to the actual constructible model preserves minimal ordinal height. -/
def constructibleWorld (W : WFWorld) : WFWorld := by
  let Z := ZFC.models_zf_l W.zfc
  let K := ZF.models_kpi_l Z
  let N := l_model_l K
  exact imageWorld W N (l_model_zfc_l Z) Subtype.val Subtype.val_injective Iff.rfl

theorem constructibleWorld_vl (W : WFWorld) :
    (constructibleWorld W).M.SatisfiesSentence Axioms.vl_axiom :=
  l_model_vl_l (ZF.models_kpi_l (ZFC.models_zf_l W.zfc))

theorem constructibleWorld_height (W : WFWorld) :
    height (constructibleWorld W) = height W := by
  let K := ZF.models_kpi_l (ZFC.models_zf_l W.zfc)
  let e : (constructibleWorld W).M.Domain → W.M.Domain := Subtype.val
  apply height_eq_of_embedding _ _ e
  refine ⟨Subtype.val_injective, ?_, ?_⟩
  · intro a y
    exact ⟨fun h => ⟨⟨y, l_transitive_l K a.property h⟩, h, rfl⟩,
      fun ⟨x, hx, he⟩ => he ▸ hx⟩
  · intro a ha
    exact ⟨⟨a, l_ordinal_l K ha⟩, rfl⟩

/-- A minimal-height constructible countable well-founded ZFC ground. -/
theorem exists_minimal_constructible_world :
    ∃ W : WFWorld, W.M.SatisfiesSentence Axioms.vl_axiom ∧
      ∀ V : WFWorld, height W ≤ height V := by
  obtain ⟨W, hW⟩ := exists_minimal_world
  exact ⟨constructibleWorld W, constructibleWorld_vl W, fun V =>
    (constructibleWorld_height W).le.trans (hW V)⟩

end

end Formalizations.MeetingMADNegativeInner


