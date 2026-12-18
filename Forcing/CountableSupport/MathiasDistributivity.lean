import MathiasDenseReal

/-! Distributivity from reflected families and a later Mathias factor. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Mathias
variable {ω top w z₀ o e N θ U Q O I z d l h g c κ A L B S D V T X Y R E J F K H G i j k m n a b s x y p q r u v f t P W γ δ α : M.Domain}

open Characteristics Characteristics.Cone YesMetaZFC.SetTheory.Ideal
variable {U₀ : M.Domain → Prop} {ρ : Env M 0}
local_alias "later" => extension_l M zf D V D U₀

/-- The index bound is any checked uncountable regular cardinal
bounding the prefix continua in the terminal extension. -/
theoremₛ diagonal_at (hw : M.IsOmega ω)
    (it : Row_iteration_d pairs true ω b (successor (Definable.nameSchema formula)) ρ δ F K)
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
  obtain_dep ⟨Q,read⟩ := refinements ez (e ω)
  obtain ⟨rule,pr⟩ := rules Z hw (Definable.factor Z formula presentation.projections ρ)
  obtain_dep ⟨α,B,R,ha,_,_,hb,hr,j,h,trace⟩ :=
    RowTrace.reflect_family Z hw it.1 it.2.1 (row_iteration_proper_l Z hw rule pr it) lim
      hd hv gen ez e chk full inj nat wk reg regκ lt cap (oc_self_club_l reg.isLimitOrdinal) A Q
  obtain_dep ⟨η,sat,H,sub,gen'⟩ := factor_after Z hw presentation.projections.toOrdered
    it lim.1 ha hb hr hd hv gen h
  obtain_dep ⟨w,wn,pos⟩ := (formula_iff h.zfc η).mp sat
  have eq := PrefixMap.same_omega Z h (it.1.stages γ D V hd hv).order gen wn nat
  rw [← eq] at dense read trace ⊢
  exact meet_reflected h.zfc ez wn pos j h.injective h.full sub gen' dense read trace

/-- The upper bound uses a cofinal sequence in the splitting number.
The lower bound gives density on every cone, even for new families. -/
theoremₛ h_of_diagonal (hw : M.IsOmega w) (power : M.IsPowerSetOf P w)
    (two : M.IsHartogsNumber pairs γ κ) (reg : M.IsRegularCardinal pairs γ)
    (split : Values.SplitLeast_d pairs w γ) (all : Diagonal_d M w κ) :
    HAt_d pairs w γ := by
  obtain ⟨card,sp⟩ := (split_number Z hw power γ).mp split
  obtain_dep ⟨E,size,empty⟩ := Combinatorics.sp_h_le_cf_s_l pairs Z hw power card sp reg
  refine ⟨reg.1,⟨E,size,missed Z hw empty⟩,?_⟩
  rintro μ lt A ⟨g,ag⟩
  obtain_dep ⟨f,hf⟩ := (two.2 μ (two.1.mem lt)).mp lt
  exact no_miss Z hw all (ZF.exists_compositionInjection zf pairs ag hf)

end Mathias

end InfinitaryCombinatorics.CountableSupport
