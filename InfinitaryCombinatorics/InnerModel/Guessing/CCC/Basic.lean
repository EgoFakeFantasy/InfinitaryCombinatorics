import InfinitaryCombinatorics.InnerModel.Guessing.CCC.Cardinals
import YesMetaZFC.SetTheory.Ideal.CCCClub

/-! # The check embedding in an actual ccc extension

The zero condition is a separate parameter. No largest condition is
assumed. Any member b of the generic filter can be used for check names.
The cover theorem applies to new subsets of any old set.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing.CCC
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {B R z b w κ μ d t : M.Domain} {U : M.Domain → Prop}
variable (O : Cond_order_d M B R z) (C : M.Models ZFC) (g : Generic_d M B R z U)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "E" => extension_l M Z B R z U
local_alias "D" => preserves_zfc_l O C g
local_alias "W" => ZFC.models_zf_l D
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l

include O g in
theoremₛ check_ground (hb : U b) :
    ∃ j : Ground M E, (∀ a s, Check_d M b a s → Qval_d M B R z U s (j.val a)) ∧
      ∀ y, (E).IsOrdinal y → ∃ a, M.IsOrdinal a ∧ j.val a = y := by
  obtain_dep ⟨e,check,full,inj,old⟩ := check_map_ordinals_l O Z g hb
  exact ⟨⟨e,inj,full⟩,check,fun y m => (old y).mp m⟩

variable (hw : M.IsOmega w) (hc : Ccc_d M I w B R z) (hb : U b) (j : Ground M E)
variable (check : ∀ a s, Check_d M b a s → Qval_d M B R z U s (j.val a))
include O C g hw hc hb j check

theoremₛ preserve_infinite (inf : M.IsInfiniteCardinal I w κ) :
    (E).IsInfiniteCardinal J (j.val w) (j.val κ) :=
  ccc_infinite_cardinal_l O C g hw hc inf hb j.val j.inj j.full check

theoremₛ preserve_hartogs (inf : M.IsInfiniteCardinal I w κ) (next : M.IsHartogsNumber I t κ) :
    (E).IsHartogsNumber J (j.val t) (j.val κ) := by
  have wt := (next.2 w (hw.isOrdinal k)).mpr inf.2
  have ti : M.IsInfiniteCardinal I w t :=
    ⟨next.isCardinal Z I,subset_le C (next.1.transitive w wt)⟩
  exact j.hartogs C D inf.1 next (preserve_infinite O C g hw hc hb j check ti).1

theoremₛ preserve_cofinality (cf : M.IsCofinality I d κ) :
    (E).IsCofinality J (j.val d) (j.val κ) :=
  j.cofinality C D hw cf (fun wd =>
    ccc_regular_cardinal_l O C g hw wd hc hb j.val j.inj j.full check (cf.isRegularCardinal Z I))

theoremₛ cover_set {X : M.Domain} {T : (E).Domain}
    (inf : M.IsInfiniteCardinal I w μ) (sub : (E).MemberSubset T (j.val X))
    (small : (E).CardinalLessOrEqual J T (j.val μ)) :
    ∃ Y, M.MemberSubset Y X ∧ M.CardinalLessOrEqual I Y μ ∧ (E).MemberSubset T (j.val Y) := by
  have refl : M.CardinalLessOrEqual I μ μ := subset_le C (fun _ m => m)
  obtainₛ P, product := ⟪μ × μ⟫ using I via Z
  obtain_dep ⟨Y,yx,yp,ty⟩ := ccc_set_cover_l O C g hc hb inf.2 refl product
    j.val j.inj j.full check sub small
  exact ⟨Y,yx,transLE C yp (ZF.infinite_product_l I Z hw inf refl refl product),ty⟩

end InfinitaryCombinatorics.DoddJensen.Guessing.CCC
