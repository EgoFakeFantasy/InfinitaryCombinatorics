import ChainSentence
import LocalizationChain
import RandomIteration
import LaverIteration
import LongModels

/-! Concrete iterations over a CH ground. The parameters ω, κ, γ are
the ground's own ω, ω₁, ω₂. For finite support with a chain condition
we also identify their images in the quotient extension. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace Definable

variable (φ : UnarySchema 2)

variable {ω κ γ D V : M.Domain} {U : M.Domain → Prop}

def CardinalImages (ω κ γ D V : M.Domain) (U : M.Domain → Prop) : Prop :=
  let N := extension_l M zf D V D U
  ∃ (nz : N.Models ZFC) (b : M.Domain) (e : M.Domain → N.Domain), U b ∧ Function.Injective e ∧
    (∀ a s, Check_d M b a s → Qval_d M D V D U s (e a)) ∧
    (∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y) ∧
    N.IsOmega (e ω) ∧ N.IsHartogsNumber (pairing nz) (e κ) (e ω) ∧
    N.IsHartogsNumber (pairing nz) (e γ) (e κ) ∧ N.IsRegularCardinal (pairing nz) (e γ) ∧
    ∀ μ, M.IsInfiniteCardinal pairs ω μ → N.IsInfiniteCardinal (pairing nz) (e ω) (e μ)

theoremₛ preserve_cardinals (hw : M.IsOmega ω) (one : M.IsHartogsNumber pairs κ ω)
    (two : M.IsHartogsNumber pairs γ κ) (O : Cond_order_d M D V D)
    (cc : Ccc_d M pairs ω D V D) (gen : Generic_d M D V D U) :
    CardinalImages Z ω κ γ D V U := by
  have ez := preserves_zfc_l O Z gen
  obtain_dep ⟨b,hb⟩ := gen.inhabited
  obtain_dep ⟨e,chk,full,inj⟩ := check_map_l O zf gen hb
  have nat := image_omega_kp_l e inj full zf (ZF.modelsKP (ZFC.models_zf_l ez)) hw
  have big : Ccc_d M pairs κ D V D := by
    obtainₛ f, hf := ⟪idₛ(ω)⟫ using pairs
    have lt := (one.2 ω (hw.isOrdinal kp)).mpr ⟨f,hf.1⟩
    obtain_dep ⟨i,hi⟩ := ZF.exists_inclusionInjection zf pairs (one.1.transitive.memberSubset lt)
    intro A ant
    obtain_dep ⟨j,hj⟩ := cc A ant
    exact ZF.exists_compositionInjection zf pairs hj hi
  obtain ⟨first,second,reg⟩ :=
    preserve_two Z hw one two O (ccc_proper_l O Z hw cc) big gen hb ez e chk full inj nat
  exact ⟨ez,b,e,hb,inj,chk,full,nat,first,second,reg,
    fun μ h => ccc_infinite_cardinal_l O Z gen hw cc h hb e inj full chk⟩

/-- A history and generic over an actual countable ground. -/
def HasLongModel (countable : Bool) : Prop :=
  ∃ (N : Structure.{1}) (nz : N.Models ZFC) (enum : Nat → N.Domain),
    Function.Surjective enum ∧ ∃ ω κ γ P δ b F G D V U,
      GroundCH_d (pairing nz) ω κ γ P ∧ N.SuccessorOf δ γ ∧
      Row_iteration_d (pairing nz) countable ω b (successor (nameSchema φ)) (nilEnv ω) δ F G ∧
      Entry_d N γ D F ∧ Entry_d N γ V G ∧ Row_stage_d N γ D V b ∧
      Generic_d N D V D U ∧ (extension_l N (ZFC.models_zf_l nz) D V D U).Models ZFC

theoremₛ long_model (countable : Bool) (spec : Ordered.{1} φ) : HasLongModel φ countable := by
  obtain_dep ⟨N,nz,⟨enum,onto⟩,ω,κ,γ,P,data⟩ := ch_ground
  obtain_dep ⟨δ,b,F,G,D,V,next,it,hd,hv,st⟩ :=
    supported nz φ countable spec data.1 data.2.2.1.1
  obtain_dep ⟨U,gen,_⟩ := internal_generic_l st.order enum onto st.base
    (fun eq => KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l nz)) D (eq ▸ st.base))
  exact ⟨N,nz,enum,onto,ω,κ,γ,P,δ,b,F,G,D,V,U,data,next,it,hd,hv,st,gen,
    preserves_zfc_l st.order nz gen⟩

def HasChainModel : Prop :=
  ∃ (N : Structure.{1}) (nz : N.Models ZFC) (enum : Nat → N.Domain),
    Function.Surjective enum ∧ ∃ ω κ γ P δ b F G D V U,
      GroundCH_d (pairing nz) ω κ γ P ∧ N.SuccessorOf δ γ ∧
      Row_iteration_d (pairing nz) false ω b (successor (nameSchema φ)) (nilEnv ω) δ F G ∧
      Entry_d N γ D F ∧ Entry_d N γ V G ∧ Generic_d N D V D U ∧
      (∀ i A T, Entry_d N i A F → Entry_d N i T G → Ccc_d N (pairing nz) ω A T A) ∧
      CardinalImages nz ω κ γ D V U

theoremₛ chain_model (spec : IsCCC.{1} φ) : HasChainModel φ := by
  obtain_dep ⟨N,nz,enum,onto,ω,κ,γ,P,δ,b,F,G,D,V,U,data,next,it,hd,hv,st,gen,_⟩ :=
    long_model φ false spec.toOrdered
  have cc := chain nz φ spec data.1 it
  exact ⟨N,nz,enum,onto,ω,κ,γ,P,δ,b,F,G,D,V,U,data,next,it,hd,hv,gen,cc,
    preserve_cardinals nz data.1 data.2.1 data.2.2.1 st.order (cc γ D V hd hv) gen⟩

end Definable

open Definable

theoremₛ Cohen.derives_iteration : Derives ZFC (chainRows Definable.omegaCohen) :=
  derives_chain _ Definable.cohen_chain

theoremₛ Cohen.long_extension : HasChainModel Definable.omegaCohen :=
  chain_model _ Definable.cohen_chain

theoremₛ Hechler.derives_iteration : Derives ZFC (chainRows Hechler.formula) :=
  derives_chain _ Hechler.chain

theoremₛ Hechler.long_extension : HasChainModel Hechler.formula :=
  chain_model _ Hechler.chain

theoremₛ EventuallyDifferent.derives_iteration : Derives ZFC (chainRows EventuallyDifferent.formula) :=
  derives_chain _ EventuallyDifferent.chain

theoremₛ EventuallyDifferent.long_extension : HasChainModel EventuallyDifferent.formula :=
  chain_model _ EventuallyDifferent.chain

theoremₛ AntiLocalization.derives_iteration : Derives ZFC (chainRows AntiLocalization.formula) :=
  derives_chain _ AntiLocalization.chain

theoremₛ AntiLocalization.long_extension : HasChainModel AntiLocalization.formula :=
  chain_model _ AntiLocalization.chain

theoremₛ Laver.derives_iteration : Derives ZFC (hasRows Laver.formula true) :=
  derives_rows _ _ Laver.ordered

theoremₛ Laver.long_extension : HasLongModel Laver.formula true :=
  long_model _ _ Laver.ordered

theoremₛ Sacks.derives_iteration : Derives ZFC (hasRows Sacks.formula true) :=
  derives_rows _ _ Sacks.ordered

theoremₛ Sacks.long_extension : HasLongModel Sacks.formula true :=
  long_model _ _ Sacks.ordered

theoremₛ Silver.derives_iteration : Derives ZFC (hasRows Silver.formula true) :=
  derives_rows _ _ Silver.ordered

theoremₛ Silver.long_extension : HasLongModel Silver.formula true :=
  long_model _ _ Silver.ordered

theoremₛ Miller.derives_iteration : Derives ZFC (hasRows Miller.formula true) :=
  derives_rows _ _ Miller.presentation.projections.toOrdered

theoremₛ Mathias.derives_iteration : Derives ZFC (hasRows Mathias.formula true) :=
  derives_rows _ _ Mathias.presentation.projections.toOrdered

theoremₛ Localization.derives_iteration : Derives ZFC (hasRows Localization.formula false) :=
  derives_rows _ _ Localization.ordered

theoremₛ Localization.long_extension : HasLongModel Localization.formula false :=
  long_model _ _ Localization.ordered

theoremₛ Localization.derives_chain_iteration : Derives ZFC (chainRows Localization.formula) :=
  derives_chain _ Localization.chain

theoremₛ Localization.preserving_extension : HasChainModel Localization.formula :=
  chain_model _ Localization.chain

theoremₛ Random.derives_iteration : Derives ZFC (hasRows Random.formula false) :=
  derives_rows _ _ Random.ordered

theoremₛ Random.long_extension : HasLongModel Random.formula false :=
  long_model _ _ Random.ordered

end InfinitaryCombinatorics.CountableSupport
