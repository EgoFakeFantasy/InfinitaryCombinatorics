import Formalizations.UniversalNull.PatchTests

/-! Filter of trials meeting finite prescriptions. A change of real code costs one additional mesh interval. -/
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

section
variable (K₀ : kpair_convention_l.Interpretation M)
set_predicate PatchTail_d / patchTail_m (w f F I W) in M using K₀ :=
  ⟪∃ m ∈ w, ∃ E, finite_sat_l(w,E) ∧
    ∀ D ∈ I, patch_sat_l(w,f,F,E,m,D) → D ∈ W⟫
set_predicate PatchFilter_d / patchFilter_m (w f F I L) in M using K₀ :=
  ⟪∀ W, W ∈ L ↔ W ⊆ I ∧ PatchTail_d(w,f,F,I,W)⟫
end

theoremₛ patch_filter (hw : M.IsOmega w) (meetPatch : ∀ E, fin E → ∀ m, M.mem m w → ∃ D, M.mem D I ∧ Patch_d pairs w f F E m D)
    (space : TrialSpace_d pairs w J I) :
    ∃ L, Trials_d pairs w J I L ∧ PatchFilter_d pairs w f F I L := by
  obtainₛ L,cut := ⟪W ∈ 𝒫(I) | patchTail_sat_l(w,f,F,I,W)⟫ using pairs
  refine ⟨L,⟨fun U h => (space U).mp h,⟨fun W h => ((cut W).mp h).1,?_,?_,?_⟩,?_⟩,cut⟩
  · exact (cut I).mpr ⟨fun _ h => h,_,(0 : Mesh Z hw).mem,_,(0 : Mesh Z hw).small,fun _ h _ => h⟩
  · intro U V ul uv vi
    obtain ⟨_,m,hm,E,fe,ok⟩ := (cut U).mp ul
    exact (cut V).mpr ⟨vi,m,hm,E,fe,fun d h g => uv _ (ok d h g)⟩
  · intro U V ul vl
    obtain ⟨ui,m,hm,E,fe,ok⟩ := (cut U).mp ul
    obtain ⟨_,n,hn,W,fw,ok'⟩ := (cut V).mp vl
    obtainₛ X,un := ⟪E ∪ W⟫
    obtainₛ Y,meet := ⟪D ∈ U | D ∈ V⟫
    have upper : ∃ b, M.mem b w ∧ M.MemberSubset m b ∧ M.MemberSubset n b := by
      rcases (hw.isOrdinal kp).compare_eq_l Z.1 hm hn with rfl|l|l
      · exact ⟨m,hm,fun _ h => h,fun _ h => h⟩
      · exact ⟨n,hn,((hw.isOrdinal kp).mem hn).transitive.memberSubset l,fun _ h => h⟩
      exact ⟨m,hm,fun _ h => h,((hw.isOrdinal kp).mem hm).transitive.memberSubset l⟩
    obtain ⟨b,hb,mb,nb⟩ := upper
    refine ⟨Y,(cut Y).mpr ⟨fun D h => ui D ((meet D).mp h).1,b,hb,X,
      ZF.finite_union_l pairs zf hw fe fw un,?_⟩,fun D h => ((meet D).mp h).1,
      fun D h => ((meet D).mp h).2⟩
    intro D hd test
    apply (meet D).mpr
    constructor
    · apply ok _ hd
      intro x hx r xr
      obtain ⟨s,hs,eq,ack⟩ := test _ ((un _).mpr (.inl hx)) _ xr
      exact ⟨s,hs,eq,fun i hi => ack i (mb i hi)⟩
    apply ok' _ hd
    intro x hx r xr
    obtain ⟨s,hs,eq,ack⟩ := test _ ((un _).mpr (.inr hx)) _ xr
    exact ⟨s,hs,eq,fun i hi => ack i (nb i hi)⟩
  intro W wl
  obtain ⟨_,m,hm,E,fe,ok⟩ := (cut W).mp wl
  obtain ⟨D,hd,h⟩ := meetPatch _ fe _ hm
  exact ⟨D,ok _ hd h⟩

theoremₛ patch_limit (hw : M.IsOmega w) (hr : UnitReal_d pairs w r)
    (tr : Trials_d pairs w J I L) (base : PatchFilter_d pairs w f F I L)
    (ultra : FilterZF.Maximal_d (ℳ := M) I H) (sub : M.MemberSubset L H)
    (xr : ent x r f) (lim : Limit_d pairs w H F x s) : ValueEq_d M r s := by
  have hs := real_limit Z hw tr ultra lim
  apply from_near hr hs (1+1+1+1 : Mesh Z hw)
  intro n
  obtainₛ E,one := ⟪{x}⟫
  have fe : fin E := ZF.finite_insert_l pairs zf hw (0 : Mesh Z hw).small (a := x)
    (fun i => (one i).trans ⟨Or.inr,fun h => h.resolve_left (Mesh.empty i)⟩)
  let m := (n+1).val
  obtainₛ W,cut := ⟪D ∈ I | patch_sat_l(w,f,F,E,m,D)⟫ using pairs
  have wl := (base W).mpr ⟨fun D h => ((cut D).mp h).1,m,(n+1).mem,E,fe,
    fun D hd test => (cut D).mpr ⟨hd,test⟩⟩
  have nl := digit_entry hs n
  obtain ⟨V,vh,cell⟩ := lim.2 _ _ nl
  obtain ⟨D,_,dw,dv⟩ := common_trial ultra (sub _ wl) vh
  obtain ⟨t,ht,eq,ack⟩ := ((cut D).mp dw).2 x ((one x).mpr rfl) _ xr
  have h := ack _ (Mesh.succ n).predecessor_mem _ _ (digit_entry ht n) (cell D dv)
  constructor
  · rw [← add_assoc]
    exact le_trans ((value_le hr ht).mp eq.1 n)
      (add_le_add_left ((three_iff Z (digit ht n) (digit hs n)).mp h.1) 1)
  rw [add_comm (1+1+1 : Mesh Z hw) 1,← add_assoc]
  exact le_trans ((three_iff Z (digit hs n) (digit ht n)).mp h.2)
    (add_le_add_left ((value_le ht hr).mp eq.2 n) _)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
