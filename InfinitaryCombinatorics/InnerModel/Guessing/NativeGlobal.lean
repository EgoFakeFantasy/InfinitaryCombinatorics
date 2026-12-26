import InfinitaryCombinatorics.InnerModel.Guessing.NativePr
import InfinitaryCombinatorics.InnerModel.Guessing.Global

/-! # Full-graph meaning of the global guessing sentences

The final application starts with pp, uses the existing equivalence
with the inclusion sentence and consumes a derivation in the original
kernel. All native cardinals involved have the same universe parameter.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open Set Cardinal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.Model.SmallGraph
open InfinitaryCombinatorics.Jensen InfinitaryCombinatorics.Constructible
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Constructible.Universe
universe u
open Ordinal PcfProject YesMetaZFC.SetTheory.Ideal
open ShelahGuessing
variable {μ κ θ χ : Cardinal.{u}} {α : Ordinal.{u}}

theorem graph_omega :
    V.{u}.IsOmega (ordinals.val (ℵ₀ : Cardinal.{u}).ord) := by
  rw [ord_aleph0]
  exact ordinals.omega

theorem graph_one :
    V.{u}.IsHartogsNumber (pairs zf) (ordinals.val (ℵ₁ : Cardinal.{u}).ord)
      (ordinals.val (ℵ₀ : Cardinal.{u}).ord) := by
  rw [← succ_aleph0]
  exact hartogs _

theorem graph_cf (hk : ℵ₀ ≤ κ) :
    V.IsCofinality (pairs zf) (ordinals.val κ.ord.cof.ord) (ordinals.val κ.ord) := by
  have lim := ZF.infiniteCardinal_isLimitOrdinal zf (pairs zf) graph_omega
    (ZF.omega_cardinal_l (pairs zf) zf graph_omega) (omega_infinite_iff.mpr hk)
  exact (cofinality_iff lim).mpr rfl

theorem range_iff :
    MeetingRange (pairs zf) (ordinals.val (ℵ₀ : Cardinal.{u}).ord) (ordinals.val θ.ord)
      (ordinals.val μ.ord) ↔ ∀ ρ : Cardinal.{u}, θ ≤ ρ → ρ < μ → H θ ρ := by
  constructor
  · exact fun h ρ tr rm => hasMeeting_iff.mp (h _ (ordinals.into (ord_lt_ord.mpr rm))
      (ordinals.cardinal ρ) (ordinals.le.mpr (ord_le_ord.mpr tr)))
  intro h a am ca ta
  obtain ⟨ρ,rfl⟩ := initial ca
  exact hasMeeting_iff.mpr (h ρ (ord_le_ord.mp (ordinals.le.mp ta))
    (ord_lt_ord.mp (ordinals.lt.mp am)))

def GlobalGuessing : Prop :=
  ∀ θ κ μ : Cardinal.{u}, ℵ₀ ≤ θ → θ < κ → κ < μ → ℵ₀ < κ.ord.cof →
    (∀ ρ : Cardinal.{u}, θ ≤ ρ → ρ < μ → H θ ρ) → Pr μ κ

def AboveGuessing : Prop :=
  ∀ κ μ : Cardinal.{u}, ℵ₁ < κ → κ < μ → ℵ₀ < κ.ord.cof → Pr μ κ

theorem global_native_iff :
    V.{u}.SatisfiesSentence globalPrinciple ↔ GlobalGuessing.{u} := by
  rw [global_iff zf]
  constructor
  · intro h θ κ μ ht tk km hc meet
    exact localPr_iff.mp (h _ _ _ _ _ graph_omega (omega_infinite_iff.mpr ht)
      (ordinals.cardinal κ) (ordinals.cardinal μ) (ordinals.into (ord_lt_ord.mpr tk))
      (ordinals.into (ord_lt_ord.mpr km)) (graph_cf (ht.trans tk.le))
      (ordinals.into (ord_lt_ord.mpr hc)) (range_iff.mpr meet))
  intro h w t a b d hw it ca cb ta ab cf wd meet
  obtain rfl := hw.eq_l zf.1 graph_omega
  obtain ⟨θ,rfl⟩ := initial it.1
  obtain ⟨κ,rfl⟩ := initial ca
  obtain ⟨μ,rfl⟩ := initial cb
  obtain rfl := cofinality_read cf
  exact localPr_iff.mpr (h θ κ μ (omega_infinite_iff.mp it)
    (ord_lt_ord.mp (ordinals.lt.mp ta)) (ord_lt_ord.mp (ordinals.lt.mp ab))
    (ord_lt_ord.mp (ordinals.lt.mp wd)) (range_iff.mp meet))

theorem above_native_iff :
    V.{u}.SatisfiesSentence aboveOmegaOne ↔ AboveGuessing.{u} := by
  rw [above_iff zf]
  constructor
  · intro h κ μ hk km hc
    exact localPr_iff.mp (h _ _ _ _ _ graph_omega graph_one (ordinals.cardinal κ)
      (ordinals.cardinal μ) (ordinals.into (ord_lt_ord.mpr hk))
      (ordinals.into (ord_lt_ord.mpr km)) (graph_cf (aleph0_lt_aleph_one.le.trans hk.le))
      (ordinals.into (ord_lt_ord.mpr hc)))
  intro h w t a b d hw next ca cb ta ab cf wd
  obtain rfl := hw.eq_l zf.1 graph_omega
  obtain rfl := unique_hartogs next graph_one
  obtain ⟨κ,rfl⟩ := initial ca
  obtain ⟨μ,rfl⟩ := initial cb
  obtain rfl := cofinality_read cf
  exact localPr_iff.mpr (h κ μ (ord_lt_ord.mp (ordinals.lt.mp ta))
    (ord_lt_ord.mp (ordinals.lt.mp ab)) (ord_lt_ord.mp (ordinals.lt.mp wd)))

theorem global_from_derivation : GlobalGuessing.{u} :=
  global_native_iff.mp (FirstOrderSemantics.sound_l sg_project_zfc global_derives)

theorem above_of_ssh_from_derivation (ssh : PCF.ShelahStrong.{u}) : AboveGuessing.{u} :=
  above_native_iff.mp ((implication_iff _ _).mp
    (FirstOrderSemantics.sound_l sg_project_zfc inclusion_above_derives)
    (inclusion_ssh_iff.mpr ssh))

theorem inner_measurable_of_above_failure (h : ¬ AboveGuessing.{u}) :
    HasInnerMeasurable.{u} := by
  apply Classical.byContradiction
  intro no
  exact h (above_native_iff.mp (FirstOrderSemantics.sound_l (nativeModels no) above_derives))

end InfinitaryCombinatorics.DoddJensen.Guessing
