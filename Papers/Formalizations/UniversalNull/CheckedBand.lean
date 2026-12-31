import Formalizations.UniversalNull.BandPrice
import Formalizations.UniversalNull.CheckedFloor

/-! A new marginal in an extension can use the old masked bounds at all internal precisions. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P Q f g h x y u v a b i j m n r s t X Y A B V T : M.Domain}
variable {R D k l p q c d A₀ N O C E F G H I J K L S U W z o : M.Domain}
variable {X₀ X₁ Y₀ Y₁ E₀ E₁ W₀ W₁ V₀ V₁ T₀ T₁ u₀ u₁ a₀ a₁ b₀ b₁ c₀ c₁ n₀ n₁ : M.Domain}
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "fn" => M.IsSetFunctionFromTo pairs
open YesMetaZFC.SetTheory.Internal
variable {μ ν ξ η α β γ δ ρ σ τ E₂ X₂ Y₂ K₀ K₁ K₂ A₁ A₂ : M.Domain}
variable {e e₀ e₁ d₀ d₁ t₀ t₁ s₀ s₁ p₀ p₁ q₀ q₁ r₀ r₁ : M.Domain}
variable (hw : M.IsOmega w) (py : pow P w)
open BooleanZF Compression Birth Samples RandomInput
variable (hw : M.IsOmega w) (alg : Cba_d pairs B S z)
local_alias "meetB" => Meet_d pairs B S
local_alias "negB" => fun x => Imp_d pairs B S x z
local_alias "supB" => Bsup_d pairs B S
open Samples.Mesh Samples.Pricing Forest Insertion
variable {N₀ : Structure.{u}} (Z' : N₀.Models ZFC) (ι : M.Domain → N₀.Domain)
    (inj : Function.Injective ι) (all : ∀ q v, N₀.mem v (ι q) ↔ ∃ x, M.mem x q ∧ ι x = v)
    (nat : N₀.IsOmega (ι w)) {f' g' s' t' : N₀.Domain}
local_alias "tar" => kpair_interpretation_l N₀ (And.left Z') (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l Z')))
local_alias "edge" => image_entry_iff_l ι inj all (KP.exists_pair kp) Z'.1
local_alias "im" => image_member_l ι inj all

include Z Z' inj all in
theoremₛ checked_band (band : MaskedBand_d M w T d m a U Y N) :
    MaskedBand_d N₀ (ι w) (ι T) (ι d) (ι m) (ι a) (ι U) (ι Y) (ι N) := by
  intro l hl W mw
  obtain_dep ⟨j,hj,rfl⟩ := (all _ _).mp hl
  obtain_dep ⟨V,mv,rfl⟩ := (checked_mark Z Z' ι inj all).mp mw
  have ans := band _ hj _ mv
  constructor
  · rintro ⟨p,pv,pu,py⟩
    obtain_dep ⟨q,qv,rfl⟩ := (all _ _).mp pv
    obtain ⟨one,two⟩ := ans.1 ⟨q,qv,(im).mp pu,(im).mp py⟩
    constructor
    · intro i hi
      obtain ⟨b,hb,rfl⟩ := (all _ _).mp hi
      exact (one b hb).imp (im).mpr (congrArg ι)
    intro i hi
    obtain ⟨b,hb,rfl⟩ := (all _ _).mp hi
    exact (two b hb).imp (im).mpr (congrArg ι)
  rintro ⟨p,pv,pn⟩ i hi
  obtain_dep ⟨q,qv,rfl⟩ := (all _ _).mp pv
  obtain_dep ⟨b,hb,_⟩ := (all _ _).mp hi
  exact ans.2 ⟨q,qv,(im).mp pn⟩ _ hb

variable {r' : N₀.Domain} (reg : Forest.Regular_d M D R B S z)

include hw alg reg inj all nat in
theoremₛ checked_band_price (pf : Charge_d tar (ι w) (ι B) (ι S) (ι z) f')
    (int : SectionIntegral_d tar (ι w) (ι B) (ι S) (ι z) f' (ι T) g')
    (hy : M.mem Y B) (neg : Imp_d pairs B S Y z N) (ys : Entry_d N₀ (ι Y) s' f')
    (hr : UnitReal_d tar (ι w) r') (dt : Entry_d N₀ (ι d) t' g')
    (test : ∀ m, M.mem m w → ∀ a, M.mem a w → Entry_d N₀ (ι m) (ι a) r' →
      ∃ U u, Entry_d N₀ (ι U) u f' ∧ Entry_d N₀ (ι m) (ι m) u ∧ MaskedBand_d M w T d m a U Y N) :
    ProductValue_d tar (ι w) r' s' t' := by
  refine band_price Z' nat (checked_opens Z Z' ι inj all reg) pf int ((im).mpr hy)
    (Birth.checked_imp Z Z' ι inj all alg hy neg) ys hr dt ?_
  intro q
  obtain_dep ⟨n,rfl⟩ := move_onto Z Z' ι inj all hw nat q
  let m := move Z Z' ι inj all hw nat n
  obtain_dep ⟨a,ha,eq⟩ := (all _ _).mp (digit hr m).mem
  have ma : Entry_d N₀ (ι n.val) (ι a) r' := eq.symm ▸ digit_entry hr m
  obtain_dep ⟨U,u,uu,nn,band⟩ := test _ n.mem a ha ma
  have hu := (pf.2.1 _ _ uu).1
  refine ⟨ι U,u,uu,⟨hu,?_⟩,?_⟩
  · have em : digit hu m = m := Mesh.ext (digit_at (n := m) hu nn)
    exact le_trans em.ge (le_add_of_nonneg_right (Mesh.nonneg _))
  exact eq ▸ checked_band Z Z' ι inj all band

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
