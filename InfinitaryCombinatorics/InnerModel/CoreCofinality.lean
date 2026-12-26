import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoveringSuccessor
import YesMetaZFC.SetTheory.Card.Cofinality.SubsetSequence

/-! # Cofinality and Hartogs numbers in the Dodd–Jensen core

A short cofinal set must have both its members and its size witness in K.
Testing minimality with these witnesses lets the ambient language express
the cofinality calculated in K. The equivalences below need only ZF.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}

section
variable (k : M.Models KP)

set_predicate CoreShort / coreShort_m (w b a) in M using k :=
  ⟪∃ Y, Formula.satisfies_isCofinalSubset_iff(Y,a) ∧ Dj_small_d(w,b,Y)⟫

set_predicate CoreCofinality / coreCofinality_m (w d a) in M using k :=
  ⟪KP.ord0_sat_l(d) ∧ CoreShort(w,d,a) ∧ ∀ b ∈ d, ¬ CoreShort(w,b,a)⟫

set_predicate CoreHartogs / coreHartogs_m (w t a) in M using k :=
  ⟪KP.ord0_sat_l(t) ∧ ∀ b, KP.ord0_sat_l(b) → (b ∈ t ↔ Dj_small_d(w,a,b))⟫

end

section
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M) (Z : M.Models ZF)
variable {d a Y : M.Domain}
include Z

theoremₛ cofinalIndex_le (cf : M.IsCofinality I d a) (co : M.IsCofinalSubset Y a) :
    M.CardinalLessOrEqual I d Y := by
  obtain_dep ⟨g, seq, hit⟩ := ZF.cofinal_subset_sequence_l I Z cf co
  have inj := seq.isSetInjectionFromTo Z I
  refine ⟨g, ⟨inj.1.1, inj.1.2.1, ?_⟩, inj.2⟩
  intro i im
  obtain_dep ⟨x, _, ix⟩ := inj.1.2.2 i im
  exact ⟨x, hit i x ix, ix⟩

theoremₛ cofinalWitness (cf : M.IsCofinality I d a) :
    ∃ Y, M.IsCofinalSubset Y a ∧ M.CardinalLessOrEqual I Y d := by
  obtain_dep ⟨f, seq⟩ := cf.hasCofinalSequence
  obtain_dep ⟨X, ran, _⟩ := seq.isLimit.2.2
  exact ⟨X, seq.range_isCofinalSubset Z.1 ran,
    ZF.range_size_l I Z cf.isCardinal.1 (ZF.exists_inclusionInjection Z I (fun _ h => h))
      seq.isSetFunctionFromTo ran⟩

end

variable (Z : M.Models ZF) {w : M.Domain} (hw : M.IsOmega w)
local_alias "k" => ZF.modelsKP Z
local_alias "D" => dj_core_model_l Z w
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
local_alias "e" => (Subtype.val : D.Domain → M.Domain)
include hw

theoremₛ coreCofinalSubset_iff {Y a : D.Domain} :
    M.IsCofinalSubset Y.val a.val ↔ D.IsCofinalSubset Y a := by
  have im := dj_core_inner_l Z w
  have lim := KP.kp_limit_image_l l k e im.inj im.full (a := a)
  constructor
  · rintro ⟨al, sub, co⟩
    refine ⟨lim.mpr al, fun x hx => sub x.val hx, fun x => ⟨fun xa => ?_, ?_⟩⟩
    · obtain_dep ⟨y, hy, xy⟩ := (co x.val).mp xa
      exact ⟨⟨y, Y.property.transitive_l Z hy⟩, hy, xy⟩
    · rintro ⟨y, hy, xy⟩
      exact (co x.val).mpr ⟨y.val, hy, xy⟩
  · rintro ⟨al, sub, co⟩
    refine ⟨lim.mp al, fun x hx => sub ⟨x, Y.property.transitive_l Z hx⟩ hx,
      fun x => ⟨fun xa => ?_, ?_⟩⟩
    · obtain_dep ⟨y, hy, xy⟩ := (co ⟨x, a.property.transitive_l Z xa⟩).mp xa
      exact ⟨y.val, hy, xy⟩
    · rintro ⟨y, hy, xy⟩
      have ya : M.mem y a.val := sub ⟨y, Y.property.transitive_l Z hy⟩ hy
      exact (lim.mp al).1.transitive y ya x xy

theoremₛ coreShort_iff {b a : D.Domain} :
    CoreShort k w b.val a.val ↔
      ∃ Y, D.IsCofinalSubset Y a ∧ D.CardinalLessOrEqual J Y b := by
  constructor
  · rintro ⟨Y, co, sm⟩
    let y : D.Domain := ⟨Y, sm.1⟩
    exact ⟨y, (coreCofinalSubset_iff Z hw (Y := y) (a := a)).mp co,
      dj_small_core_l Z hw (a := y) (d := b) sm⟩
  · rintro ⟨Y, co, sm⟩
    exact ⟨Y.val, (coreCofinalSubset_iff Z hw).mpr co, dj_core_small_l Z hw sm⟩

theoremₛ coreCofinality_iff {d a : D.Domain} :
    CoreCofinality k w d.val a.val ↔ D.IsCofinality J d a := by
  have im := dj_core_inner_l Z w
  have ord := KP.kp_ord_image_l l k e im.inj im.full (a := d)
  constructor
  · rintro ⟨od, short, least⟩
    obtain_dep ⟨Y, co, _, yd⟩ := (coreShort_iff Z hw (b := d) (a := a)).mp short
    obtain_dep ⟨v, cf⟩ := ZF.cofinality_exists_l J W co.1
    rcases KP.ordinal_trichotomy_l l cf.isCardinal.1 (ord.mpr od) with eq | vd | dv
    · exact eq ▸ cf
    · exact (least v.val vd ((coreShort_iff Z hw (b := v) (a := a)).mpr
        (cofinalWitness J W cf))).elim
    · obtain_dep ⟨_, vy⟩ := cofinalIndex_le J W cf co
      exact (ZF.cardinal_not_le_member_l J W cf.isCardinal dv
        (ZF.exists_compositionInjection W J vy yd)).elim
  · intro cf
    refine ⟨ord.mp cf.isCardinal.1, (coreShort_iff Z hw (b := d) (a := a)).mpr
      (cofinalWitness J W cf), ?_⟩
    intro b bd short
    let v : D.Domain := ⟨b, d.property.transitive_l Z bd⟩
    obtain_dep ⟨Y, co, _, yv⟩ := (coreShort_iff Z hw (b := v) (a := a)).mp short
    obtain_dep ⟨_, dy⟩ := cofinalIndex_le J W cf co
    exact ZF.cardinal_not_le_member_l J W cf.isCardinal (show D.mem v d from bd)
      (ZF.exists_compositionInjection W J dy yv)

theoremₛ coreHartogs_iff {t a : D.Domain} :
    CoreHartogs k w t.val a.val ↔ D.IsHartogsNumber J t a := by
  have im := dj_core_inner_l Z w
  have ord := KP.kp_ord_image_l l k e im.inj im.full (a := t)
  constructor
  · rintro ⟨ot, h⟩
    refine ⟨ord.mpr ot, fun b ob => ?_⟩
    have eq := h b.val ((KP.kp_ord_image_l l k e im.inj im.full).mp ob)
    exact ⟨fun bt => dj_small_core_l Z hw (a := b) (d := a) (eq.mp bt),
      fun sm => eq.mpr (dj_core_small_l Z hw sm)⟩
  · rintro ⟨ot, h⟩
    refine ⟨ord.mp ot, fun b ob => ?_⟩
    let v : D.Domain := ⟨b, dj_core_ordinal_l Z _ ob⟩
    have eq := h v ((KP.kp_ord_image_l l k e im.inj im.full (a := v)).mpr ob)
    exact ⟨fun bt => dj_core_small_l Z hw (eq.mp bt),
      fun sm => eq.mpr (dj_small_core_l Z hw (a := v) (d := a) sm)⟩

end InfinitaryCombinatorics.DoddJensen
