import InfinitaryCombinatorics.InnerModel.Guessing.CCC.Basic
import InfinitaryCombinatorics.InnerModel.Guessing.Countable

/-! # Preservation of the inclusion-cofinality formulas

The ground family itself covers new requests at every infinite width
μ below κ. The two lower bounds are proved in the extension, again
with equality in the low-cofinality branch. This handles all widths,
as needed for the pp formulation of SSH. At width ω the same proof
uses only the countable instance in the ground model.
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

variable (hw : M.IsOmega w) (hc : Ccc_d M I w B R z) (hb : U b)
include O C g hw hc hb

theoremₛ preserve_blocks (j : Ground M E)
    (check : ∀ a s, Check_d M b a s → Qval_d M B R z U s (j.val a))
    (inf : M.IsInfiniteCardinal I w μ) (blocks : Blocks I κ μ t) :
    Blocks J (j.val κ) (j.val μ) (j.val t) := by
  obtain_dep ⟨P,size,small,cover⟩ := blocks
  refine ⟨j.val P,j.le C D size,?_,?_⟩
  · intro x m
    obtain_dep ⟨X,xp,rfl⟩ := (j.full P x).mp m
    obtain ⟨sub,le⟩ := small X xp
    exact ⟨j.subset.mpr sub,j.le C D le⟩
  intro X sub le
  obtain_dep ⟨Y,yk,ym,xy⟩ := cover_set O C g hw hc hb j check inf sub le
  obtain_dep ⟨Q,qp,yq⟩ := cover Y yk ym
  exact ⟨j.val Q,j.mem.mpr qp,fun x m => (j.subset.mpr yq) x (xy x m)⟩

theoremₛ preserve_width (j : Ground M E)
    (check : ∀ a s, Check_d M b a s → Qval_d M B R z U s (j.val a))
    (old : ∀ y, (E).IsOrdinal y → ∃ a, M.IsOrdinal a ∧ j.val a = y)
    (inf : M.IsInfiniteCardinal I w μ)
    (law : ∀ κ d t, M.IsUncountableCardinal I w κ → M.mem μ κ →
      M.IsCofinality I d κ → M.IsHartogsNumber I t κ →
      (M.MemberSubset d μ → MinimumBlocks I κ μ t) ∧ (M.mem μ d → MinimumBlocks I κ μ κ))
    {a d' t' : (E).Domain} (ca : (E).IsUncountableCardinal J (j.val w) a)
    (ma : (E).mem (j.val μ) a) (cd : (E).IsCofinality J d' a)
    (next : (E).IsHartogsNumber J t' a) :
    ((E).MemberSubset d' (j.val μ) → MinimumBlocks J a (j.val μ) t') ∧
    ((E).mem (j.val μ) d' → MinimumBlocks J a (j.val μ) a) := by
  obtain_dep ⟨κ,_,rfl⟩ := old a ca.1.1
  have ck : M.IsUncountableCardinal I w κ := ⟨j.cardinal_down C D ca.1,j.mem.mp ca.2⟩
  have im := preserve_infinite O C g hw hc hb j check inf
  have mk := j.mem.mp ma
  have ik : M.IsInfiniteCardinal I w κ := ⟨ck.1,subset_le C (ck.1.1.transitive w ck.2)⟩
  have lim := ZF.infiniteCardinal_isLimitOrdinal Z I hw (ZF.omega_cardinal_l I Z hw) ik
  obtain_dep ⟨d,cf⟩ := ZF.cofinality_exists_l I Z lim
  obtain_dep ⟨t,ht⟩ := ZF.exists_hartogsNumber Z I κ
  have cf' := preserve_cofinality O C g hw hc hb j check cf
  have ht' := preserve_hartogs O C g hw hc hb j check ik ht
  have eq : t' = j.val t := W.1.eq_of_same_members _ _ (fun i => ⟨
    fun h => (ht'.2 i (next.1.mem h)).mpr ((next.2 i (next.1.mem h)).mp h),
    fun h => (next.2 i (ht'.1.mem h)).mpr ((ht'.2 i (ht'.1.mem h)).mp h)⟩)
  subst t'
  obtain rfl := cd.eq cf'
  have base := law κ d t ck mk cf ht
  constructor
  · intro dm
    exact ⟨preserve_blocks O C g hw hc hb j check inf (base.1 (j.subset.mp dm)).1,
      fun _ cov => inclusionJump D (j.omega C D hw) ca.1 cf' dm ma ht' cov⟩
  intro md
  exact ⟨preserve_blocks O C g hw hc hb j check inf (base.2 (j.mem.mp md)).1,
    fun _ cov => inclusionLower D (j.omega C D hw) im ca ma cov⟩

theoremₛ preserve_inclusion (law : InclusionLaw I) : InclusionLaw J := by
  obtain_dep ⟨j,check,old⟩ := check_ground O C g hb
  intro w' a m d' t' hw' ca im ma cd next
  obtain rfl := hw'.eq_l W.1 (j.omega C D hw)
  obtain_dep ⟨μ,_,rfl⟩ := old m im.1.1
  have inf := j.infinite_down C D hw im
  exact preserve_width O C g hw hc hb j check old inf
    (fun κ d t ck => law w κ μ d t hw ck inf) ca ma cd next

theoremₛ preserve_countable (law : CountableLaw I) : CountableLaw J := by
  obtain_dep ⟨j,check,old⟩ := check_ground O C g hb
  intro w' a d' t' hw' ca cd next
  obtain rfl := hw'.eq_l W.1 (j.omega C D hw)
  exact preserve_width O C g hw hc hb j check old (omega_le C hw)
    (fun κ d t ck _ => law w κ d t hw ck) ca ca.2 cd next

end InfinitaryCombinatorics.DoddJensen.Guessing.CCC
