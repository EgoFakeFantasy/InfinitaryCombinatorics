import RecordValue
import OmegaTwo

/-! Reflect the terminal requests at one stage and use the next tree real. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace GroupwiseTrees
open YesMetaZFC.SetTheory.Descriptive YesMetaZFC.SetTheory.Combinatorics
open Characteristics.Groupwise
variable {w A T B R S p q r x y t s v u n a b i k m f g H D E J X Y L j z P F Q C W κ γ δ α : M.Domain}

open YesMetaZFC.SetTheory.Ideal

def TreeSchema (θ : UnarySchema 2) : Prop :=
  ∀ (N : Structure.{u}) (z : N.Models ZFC) (η : Env N 3),
    Formula.satisfies η θ.code.erase → ∃ w B R, N.IsOmega w ∧
      Pruning (pairing z) w (η.bound 1) (η.bound 2) B R (η.bound 0)

theoremₛ miller : TreeSchema.{u} Miller.formula := by
  intro N z η sat
  obtain_dep ⟨w,hw,pos⟩ := (Miller.formula_iff z η).mp sat
  exact ⟨w,_,_,hw,miller_pruning z hw pos⟩

theoremₛ laver : TreeSchema.{u} Laver.formula := by
  intro N z η sat
  obtain_dep ⟨w,hw,pos⟩ := (TreeFactor.formula_iff z Laver.test η).mp sat
  obtain_dep ⟨B,R,ok⟩ := laver_pruning z hw pos
  exact ⟨w,B,R,hw,ok⟩

variable {ω V K : M.Domain}
variable {U₀ : M.Domain → Prop} {ρ : Env M 0}
local_alias "later" => extension_l M zf D V D U₀

/-- The index bound is any checked uncountable regular cardinal
bounding the prefix continua in the terminal extension. -/
theoremₛ diagonal_at {θ : UnarySchema 2} (spec : Definable.IsProper.{u} θ)
    (kind : TreeSchema.{u} θ) (hw : M.IsOmega ω)
    (it : Row_iteration_d pairs true ω b (successor (Definable.nameSchema θ)) ρ δ F K)
    (lim : BoundedLimit Z ω γ)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (gen : Generic_d M D V D U₀)
    (ez : (later).Models ZFC) (e : M.Domain → (later).Domain)
    (chk : ∀ a s, Check_d M b a s → Qval_d M D V D U₀ s (e a))
    (full : ∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y) (inj : Function.Injective e)
    (nat : (later).IsOmega (e ω)) (wk : e ω ∈ e κ)
    (reg : (later).IsRegularCardinal (pairing ez) (e γ))
    (regκ : (later).IsRegularCardinal (pairing ez) (e κ)) (lt : e κ ∈ e γ)
    (cap : PrefixBound Z ez γ F K (e κ)) :
    Diagonal_d (later) (e ω) (e κ) := by
  intro A dense
  obtain_dep ⟨Q,read⟩ := requests ez (e ω)
  obtain ⟨rule,pr⟩ := rules Z hw (Definable.factor Z θ spec ρ)
  obtain_dep ⟨α,B,R,ha,_,_,hb,hr,j,h,trace⟩ :=
    RowTrace.reflect_family Z hw it.1 it.2.1 (row_iteration_proper_l Z hw rule pr it) lim
      hd hv gen ez e chk full inj nat wk reg regκ lt cap (oc_self_club_l reg.isLimitOrdinal) A Q
  obtain_dep ⟨η,sat,H,sub,gen'⟩ := factor_after Z hw spec.toOrdered
    it lim.1 ha hb hr hd hv gen h
  obtain_dep ⟨w,B',R',wn,pos⟩ := kind _ h.zfc η sat
  have eq := PrefixMap.same_omega Z h (it.1.stages γ D V hd hv).order gen wn nat
  rw [← eq] at dense read trace ⊢
  exact meet_reflected h.zfc ez wn pos j h.injective h.full sub gen' dense read trace

end GroupwiseTrees
end InfinitaryCombinatorics.CountableSupport
