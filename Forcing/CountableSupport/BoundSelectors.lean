import BoundAbsoluteness

/-! Two maximum-principle selectors, first for a common tail bound and then for a compatible prediction. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace Bounding

variable {ω W D V b p q r s f g h i j x y n k H Y : M.Domain}

open RowQuotient
variable {α β γ B R C S δ F K N X E L A τ a m y₀ : M.Domain} {U : M.Domain → Prop}
local_alias "later" => extension_l M zf B R B U
local_alias "atRow" => Miller.CheckedAt Z Property ω W b

open YesMetaZFC.SetTheory.Internal
variable {l t G P χ I J : M.Domain}

variable (M : Structure.{u}) in
set_predicate Tail_d / tail_m (ω l f h) in M :=
  ⟪∀ i ∈ ω, (l ∈ i ∨ l = i) → ∀ x y, entry_sat_l(i,x,f) → entry_sat_l(i,y,h) → x ∈ y⟫

variable (M : Structure.{u}) in
set_predicate Available_d / available_m (ω B C D V H W q g G l f) in M :=
  ⟪∃ r, option_sat_l(ω,C,D,V,H,W,q,g,l,r,f) ∧ accepted_sat_l(B,V,G,r)⟫

variable (M : Structure.{u}) in
set_predicate Envelope_d / envelope_m (ω B C D V H W q g G h) in M :=
  ⟪h ∈ W ∧ ∀ l ∈ ω, ∃ f, available_sat_l(ω,B,C,D,V,H,W,q,g,G,l,f) ∧ tail_sat_l(ω,l,f,h)⟫

variable (M : Structure.{u}) in
set_predicate PairAt_d / pairAt_m (ω B C D V H W q g G h l z) in M :=
  ⟪∃ r f, kpair_sat_l(z,r,f) ∧ option_sat_l(ω,C,D,V,H,W,q,g,l,r,f) ∧
    accepted_sat_l(B,V,G,r) ∧ tail_sat_l(ω,l,f,h)⟫

variable (M : Structure.{u}) in
set_predicate SelectEnv_d / selectEnv_m (t G h) in M :=
  ⟪∃ ω B C D V H W q g, context_sat_l(t,ω,B,C,D,V,H,W,q,g) ∧
    envelope_sat_l(ω,B,C,D,V,H,W,q,g,G,h)⟫

variable (M : Structure.{u}) in
set_predicate SelectPair_d / selectPair_m (t G z) in M :=
  ⟪∃ a h l, triple_sat_l(t,a,h,l) ∧
    ∃ ω B C D V H W q g, context_sat_l(a,ω,B,C,D,V,H,W,q,g) ∧
    pairAt_sat_l(ω,B,C,D,V,H,W,q,g,G,h,l,z)⟫

noncomputable def envSchema : UnarySchema 2 := { code := closedₛ selectEnv_m (.bound 2) (.bound 1) .newest }
noncomputable def pairSchema : UnarySchema 2 := { code := closedₛ selectPair_m (.bound 2) (.bound 1) .newest }

theorem env_law (ext : Extensional M) (key : Context_d M t ω B C D V H W q g) (G h : M.Domain) :
    envSchema.denote (((Definable.nilEnv G).push t).push G) h ↔ Envelope_d M ω B C D V H W q g G h := by
  have law : envSchema.denote (((Definable.nilEnv G).push t).push G) h ↔ SelectEnv_d M t G h := by
    unfold envSchema
    exact readₛ selectEnv_sat_l M ext ((((Definable.nilEnv G).push t).push G).push h)
      (.bound 2) (.bound 1) .newest
  refine law.trans ⟨?_,fun ok => ⟨ω,B,C,D,V,H,W,q,g,key,ok⟩⟩
  rintro ⟨_,_,_,_,_,_,_,_,_,other,ok⟩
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

/-- Diagonalise over the predictor for every possible length before
choosing the length. This resolves the dependence of the threshold
on the next predictor. -/
theoremₛ envelope (hw : M.IsOmega ω) (cof : Cofinal_d pairs ω W)
    (choices : ∀ l, M.mem l ω → ∃ f, Available_d M ω B C D V H W q g G l f) :
    ∃ h, Envelope_d M ω B C D V H W q g G h := by
  let ρ := ((((((((((Definable.nilEnv ω).push ω).push B).push C).push D).push V).push H).push W).push q).push g).push G
  let φ : BinarySchema 10 := {
    code := closedₛ available_m (.bound 11) (.bound 10) (.bound 9) (.bound 8) (.bound 7) (.bound 6)
      (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have read l f : φ.denote ρ l f ↔ Available_d M ω B C D V H W q g G l f :=
    readₛ available_sat_l M Z.1 ((ρ.push l).push f)
      (.bound 11) (.bound 10) (.bound 9) (.bound 8) (.bound 7) (.bound 6)
      (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨F,fn,sel⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := ω) (Y := W) (by
    intro l hl
    obtain_dep ⟨f,r,opt,active⟩ := choices l hl
    exact ⟨f,opt.2.1,(read l f).mpr ⟨r,opt,active⟩⟩)
  obtain_dep ⟨h,hh,window⟩ := diagonal Z hw cof fn (fun _ f lf => cof.1 f (fn.output_mem_of_pairMember lf))
  refine ⟨h,hh,?_⟩
  intro l hl
  obtain_dep ⟨f,_,lf⟩ := fn.2.2 l hl
  exact ⟨f,(read l f).mp (sel l f lf),fun i _ le x y ix iy => window i y iy l f x le lf ix⟩

end Bounding
end InfinitaryCombinatorics.CountableSupport
