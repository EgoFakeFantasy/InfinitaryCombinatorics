import Formalizations.UniversalNull.TrialMesh

/-! All the finite tests generate one proper filter. Every cofinal
ultrafilter gives the prescribed values on every element. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "fn" => M.IsSetFunctionFromTo pairs
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {I U J F G H K A S z B E Y W L Q : M.Domain}
open Birth
variable {C O N v u o : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "fin" => Finite_d pairs w
local_alias "prod" => M.IsCartesianProduct pairs
variable {a₀ a₁ c₀ c₁ j₀ j₁ t₀ t₁ f₀ f₁ D₀ D₁ d₀ d₁ X₀ X₁ Y₀ Y₁ u₀ u₁ r₀ r₁ : M.Domain}
open Mesh

section
variable (K₀ : kpair_convention_l.Interpretation M)
set_predicate TestTail_d / testTail_m (w A f F I W) in M using K₀ :=
  ⟪∃ m ∈ w, ∃ E, finite_sat_l(w,E) ∧
    ∀ D ∈ I, checkMeshes_sat_l(A,f,F,E,m,D) → D ∈ W⟫
set_predicate TestFilter_d / testFilter_m (w A f F I L) in M using K₀ :=
  ⟪∀ W, W ∈ L ↔ W ⊆ I ∧ TestTail_d(w,A,f,F,I,W)⟫
end

theoremₛ charge_test_filter (hw : M.IsOmega w) (alg : BooleanZF.Boolean_d pairs A R z)
    (pr : Charge_d pairs w A R z f) (pan : Panel_d pairs A R z J F)
    (voters : ∀ a, M.mem a A → ∀ r, ent a r f → NonzeroValue_d M r →
      ∃ U, M.mem a U ∧ ∀ l, M.mem l w → ∀ j, KPair_d M j l U → M.mem j J ∧ ent j U F)
    (space : TrialSpace_d pairs w J I) :
    ∃ L, Trials_d pairs w J I L ∧ TestFilter_d pairs w A f F I L := by
  obtainₛ L,cut := ⟪W ∈ 𝒫(I) | testTail_sat_l(w,A,f,F,I,W)⟫ using pairs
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
    exact fun D hd test => (meet D).mpr
      ⟨ok _ hd (fun x hx xa i hi => test x ((un x).mpr (.inl hx)) xa i (mb i hi)),
       ok' _ hd (fun x hx xa i hi => test x ((un x).mpr (.inr hx)) xa i (nb i hi))⟩
  intro W wl
  obtain ⟨_,m,hm,E,fe,ok⟩ := (cut W).mp wl
  obtain ⟨D,hd,h⟩ := charge_trial_mesh Z hw alg pr pan voters space fe hm
  exact ⟨D,ok _ hd h⟩

theoremₛ charge_test_limit (hw : M.IsOmega w) (pr : Charge_d pairs w A R z f)
    (tr : Trials_d pairs w J I L) (base : TestFilter_d pairs w A f F I L)
    (ultra : FilterZF.Maximal_d (ℳ := M) I H) (sub : M.MemberSubset L H)
    (xr : ent x r f) (lim : Limit_d pairs w H F x s) : ValueEq_d M r s := by
  obtain ⟨_,_,ff⟩ := pr.1
  have hx := ff.input_mem_of_pairMember xr
  have hr := (pr.2.1 _ _ xr).1
  have hs := real_limit Z hw tr ultra lim
  apply from_near hr hs (1+1+1 : Mesh Z hw)
  intro n
  obtainₛ E,one := ⟪{x}⟫
  have fe : fin E := ZF.finite_insert_l pairs zf hw (0 : Mesh Z hw).small (a := x)
    (fun i => (one i).trans ⟨Or.inr,fun h => h.resolve_left (Mesh.empty i)⟩)
  let m := (n+1).val
  obtainₛ W,cut := ⟪D ∈ I | checkMeshes_sat_l(A,f,F,E,m,D)⟫ using pairs
  have wl := (base W).mpr ⟨fun D h => ((cut D).mp h).1,m,(n+1).mem,E,fe,
    fun D hd test => (cut D).mpr ⟨hd,test⟩⟩
  have nl := digit_entry hs n
  obtain ⟨V,vh,cell⟩ := lim.2 _ _ nl
  obtain ⟨D,_,dw,dv⟩ := common_trial ultra (sub _ wl) vh
  have h := ((cut D).mp dw).2 x ((one x).mpr rfl) hx _ (Mesh.succ n).predecessor_mem
    _ _ _ xr (digit_entry hr n) (cell D dv)
  exact ⟨(three_iff Z (digit hr n) (digit hs n)).mp h.1,(three_iff Z (digit hs n) (digit hr n)).mp h.2⟩

theoremₛ test_filter (hw : M.IsOmega w) (alg : BooleanZF.Boolean_d pairs A R z)
    (pr : Probability_d pairs w A R z f) (all : Copies_d pairs w A R z J F)
    (space : TrialSpace_d pairs w J I) :
    ∃ L, Trials_d pairs w J I L ∧ TestFilter_d pairs w A f F I L :=
  charge_test_filter Z hw alg (charge_of_price Z pr) all.1 (voters_of_price Z hw alg pr all) space

theoremₛ test_limit (hw : M.IsOmega w) (pr : Probability_d pairs w A R z f)
    (tr : Trials_d pairs w J I L) (base : TestFilter_d pairs w A f F I L)
    (ultra : FilterZF.Maximal_d (ℳ := M) I H) (sub : M.MemberSubset L H)
    (xr : ent x r f) (lim : Limit_d pairs w H F x s) : ValueEq_d M r s :=
  charge_test_limit Z hw (charge_of_price Z pr) tr base ultra sub xr lim

end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
