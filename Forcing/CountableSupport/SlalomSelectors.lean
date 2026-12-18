import SlalomAbsolute
import HullContext

/-! First choose a covering slalom. The second selector returns the pair and certifies the existence of a sufficiently late switch. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace Narrow

variable {ω W D V b p q r s f g h i j x y n k H Y : M.Domain}
open Bounding (Table Mark_d)
variable {u v Y₀ h₀ h₁ u₀ v₀ W₀ A₀ : M.Domain}

open RowQuotient
variable {α β γ B R C S δ F K N X E L A τ a m y₀ : M.Domain} {U : M.Domain → Prop}
local_alias "later" => extension_l M zf B R B U
local_alias "atRow" => Miller.CheckedAt Z Property ω Y₀ b

open YesMetaZFC.SetTheory.Internal
variable {l t G P χ I J : M.Domain}

variable (M : Structure.{u}) in
set_predicate Tail_d / tail_m (ω l f h) in M :=
  ⟪∀ i ∈ ω, i ∉ l → ∀ x, entry_sat_l(i,x,f) → entry_sat_l(i,x,h)⟫

variable (M : Structure.{u}) in
set_predicate Available_d / available_m (ω B C D V H W q g G l f) in M :=
  ⟪∃ r, option_sat_l(ω,C,D,V,H,W,q,g,l,r,f) ∧ accepted_sat_l(B,V,G,r)⟫

variable (M : Structure.{u}) in
set_predicate Envelope_d / envelope_m (ω B C D V H W q g G W₀ h) in M :=
  ⟪h ∈ W₀ ∧ ∀ k ∈ ω, ∃ l ∈ ω, k ∈ l ∧ ∃ f,
    available_sat_l(ω,B,C,D,V,H,W,q,g,G,l,f) ∧ tail_sat_l(ω,l,f,h)⟫

variable (M : Structure.{u}) in
set_predicate PairAt_d / pairAt_m (ω B C D V H W q g G h k z) in M :=
  ⟪∃ l ∈ ω, k ∈ l ∧ ∃ r f, kpair_sat_l(z,r,f) ∧ option_sat_l(ω,C,D,V,H,W,q,g,l,r,f) ∧
    accepted_sat_l(B,V,G,r) ∧ tail_sat_l(ω,l,f,h)⟫

variable (M : Structure.{u}) in
set_predicate SelectEnv_d / selectEnv_m (t G h) in M :=
  ⟪∃ a W₀, kpair_sat_l(t,a,W₀) ∧ ∃ ω B C D V H W q g, context_sat_l(a,ω,B,C,D,V,H,W,q,g) ∧
    envelope_sat_l(ω,B,C,D,V,H,W,q,g,G,W₀,h)⟫

variable (M : Structure.{u}) in
set_predicate SelectPair_d / selectPair_m (t G z) in M :=
  ⟪∃ a h l, triple_sat_l(t,a,h,l) ∧
    ∃ ω B C D V H W q g, context_sat_l(a,ω,B,C,D,V,H,W,q,g) ∧
    pairAt_sat_l(ω,B,C,D,V,H,W,q,g,G,h,l,z)⟫

noncomputable def envSchema : UnarySchema 2 := { code := closedₛ selectEnv_m (.bound 2) (.bound 1) .newest }
noncomputable def pairSchema : UnarySchema 2 := { code := closedₛ selectPair_m (.bound 2) (.bound 1) .newest }

theorem env_law (ext : Extensional M) (key : Context_d M a ω B C D V H W q g)
    (code : KPair_d M t a W₀) (G h : M.Domain) :
    envSchema.denote (((Definable.nilEnv G).push t).push G) h ↔ Envelope_d M ω B C D V H W q g G W₀ h := by
  have law : envSchema.denote (((Definable.nilEnv G).push t).push G) h ↔ SelectEnv_d M t G h := by
    unfold envSchema
    exact readₛ selectEnv_sat_l M ext ((((Definable.nilEnv G).push t).push G).push h)
      (.bound 2) (.bound 1) .newest
  refine law.trans ⟨?_,fun ok => ⟨a,W₀,code,ω,B,C,D,V,H,W,q,g,key,ok⟩⟩
  rintro ⟨_,_,pair,_,_,_,_,_,_,_,_,_,other,ok⟩
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M code pair
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := context_coords key other
  exact ok

theorem pair_law (ext : Extensional M) (key : Context_d M a ω B C D V H W q g)
    (code : Triple_d M t a h l) (G z : M.Domain) :
    pairSchema.denote (((Definable.nilEnv G).push t).push G) z ↔
      PairAt_d M ω B C D V H W q g G h l z := by
  have law : pairSchema.denote (((Definable.nilEnv G).push t).push G) z ↔ SelectPair_d M t G z := by
    unfold pairSchema
    exact readₛ selectPair_sat_l M ext ((((Definable.nilEnv G).push t).push G).push z)
      (.bound 2) (.bound 1) .newest
  refine law.trans ⟨?_,fun ok => ⟨a,h,l,code,ω,B,C,D,V,H,W,q,g,key,ok⟩⟩
  rintro ⟨_,_,_,tr,_,_,_,_,_,_,_,_,_,other,ok⟩
  obtain ⟨rfl,rfl,rfl⟩ := triple_inj_l M code tr
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := context_coords key other
  exact ok

end Narrow

end InfinitaryCombinatorics.CountableSupport
