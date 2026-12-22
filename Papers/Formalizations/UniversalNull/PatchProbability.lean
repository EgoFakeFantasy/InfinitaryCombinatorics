import Formalizations.UniversalNull.PatchFilter

/-! Extend a densely prescribed positive charge by finite tests. No algebra of all earlier events or completeness of its embeddings is needed. -/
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
open Forest Insertion Samples
open Samples.Pricing Samples.Disintegration Birth Samples.Average Samples.Mesh

include hw in
theoremₛ patch_probability (big : BooleanZF.Cba_d pairs B S z)
    (valid : ∀ X r, ent X r g → M.mem X B ∧ UnitReal_d pairs w r ∧ NonzeroValue_d M r)
    (dense : ∀ Y, M.mem Y B → Y ≠ z → ∃ X r, ent X r g ∧ ent X Y S)
    (localize : ∀ E, fin E → (∀ X, M.mem X E → ∃ r, ent X r g) →
      ∃ A R o f k, fn k E A ∧ BooleanZF.Cba_d pairs A R o ∧ Probability_d pairs w A R o f ∧
        (∀ U, State_d pairs A R o U → ∃ H, State_d pairs B S z H ∧
          ∀ X Y, ent X Y k → (M.mem X H ↔ M.mem Y U)) ∧
        ∀ X Y r, ent X Y k → ent X r g → ∃ s, ent Y s f ∧ ValueEq_d M r s) :
    ∃ f, Probability_d pairs w B S z f ∧ ∀ X r s, ent X r g → ent X s f → ValueEq_d M r s := by
  obtain ⟨J,F,all⟩ := Samples.copies Z w B S z
  obtainₛ I,space := ⟪D ∈ 𝒫(J) | finite_sat_l(w,D) ∧ ∃ j, j ∈ D⟫ using pairs
  have meets E (fe : fin E) m (hm : M.mem m w) :
      ∃ T, M.mem T I ∧ Patch_d pairs w g F E m T := by
    obtainₛ E₀,cut := ⟪X ∈ E | ∃ r, entry_sat_l(X,r,g)⟫
    have fs := ZF.finite_subset_l pairs zf fe (Y := E₀) (fun _ h => ((cut _).mp h).1)
    obtain ⟨A,R,o,f,k,fk,alg,pr,lift,prices⟩ :=
      localize E₀ fs (fun _ h => ((cut _).mp h).2)
    obtain ⟨T,ti,patch⟩ := copy_patch Z hw fs fk alg pr all (N := I) space lift prices hm
    exact ⟨T,ti,fun X hx r xr => patch X ((cut _).mpr ⟨hx,r,xr⟩) _ xr⟩
  obtain ⟨L,tr,base⟩ := patch_filter Z hw meets (J := J) space
  obtain ⟨H,ultra,sub⟩ := FilterZF.uf_extend_l Z hw tr.2.1 tr.2.2
  obtain ⟨P,f,pw,fn',lim⟩ := limits_exist Z hw ultra B F
  have trials : Trials_d pairs w J I H := ⟨tr.1,ultra.1,ultra.2.1⟩
  have eq X r s (xr : ent X r g) (xs : ent X s f) :=
    patch_limit Z hw (valid _ _ xr).2.1 tr base ultra sub xr (lim X s xs)
  have positive : Samples.Positive_d pairs w B z H F := by
    intro Y hy nz
    obtain ⟨X,r,xr,xy⟩ := dense _ hy nz
    obtain ⟨hx,hr,pos⟩ := valid _ _ xr
    obtain_dep ⟨s,_,xs⟩ := fn'.2.2 _ hx
    have hs := real_limit Z hw tr ultra (lim X s xs)
    obtain ⟨n,hn,fr⟩ := nonzero_freq Z (lim X s xs)
      (le_positive Z hw hr hs (eq X r s xr xs).1 pos)
    refine ⟨n,hn,frequency_mono Z trials ?_ fr⟩
    rintro j _ ⟨W,jw,xw⟩
    obtain ⟨_,_,_,st⟩ := all.1
    exact ⟨W,jw,(st _ _ jw).2.1 _ xw _ hy xy⟩
  exact ⟨f,from_limits Z hw ((boolean_iff Z).mpr big.toBoolean_d).1 all.1 trials positive
    ultra (fun _ h => h) pw fn' lim,eq⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
