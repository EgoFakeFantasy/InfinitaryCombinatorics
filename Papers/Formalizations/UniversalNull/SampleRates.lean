import Formalizations.UniversalNull.SampleMarginal

/-! Realize finitely many panels on the same filter of trials, keeping
each prescribed frequency denominator. No compatibility between the
different panels of states is needed. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
variable {A B R S D V z b F G T x y a d t : M.Domain}

open InfinitaryCombinatorics.Formalizations.UniversalNull.Birth
variable {w U W X Y I J L H K Q P E C i j k l n f g h u v m p q r s : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

open CantorMass
local_alias "prod" => M.IsCartesianProduct pairs
variable {N O M' N' Q' J' I' U' V' L' F' G' E' B' D' : M.Domain}

section
variable (K₀ : kpair_convention_l.Interpretation M)
set_predicate Rates_d / rates_m (A R z J L F D) in M using K₀ :=
  ⟪panel_sat_l(A,R,z,J,F) ∧ ∀ x n, entry_sat_l(x,n,D) → frequent_sat_l(L,F,n,x)⟫

set_predicate CommonRates_d / commonRates_m (w A R z B K) in M using K₀ :=
  ⟪K ⊆ w → ∃ J I L, trials_sat_l(w,J,I,L) ∧
    ∀ i ∈ K, ∀ D, entry_sat_l(i,D,B) → ∃ F, Rates_d(A,R,z,J,L,F,D)⟫
end

theoremₛ reindex_panel (panel : Panel_d pairs A R z J F)
    (fn : M.IsSetFunctionFromTo pairs f N J) :
    ∃ G, Panel_d pairs A R z N G ∧ ∀ c j, ent c j f → ∀ x, Vote_d M F x j → Vote_d M G x c := by
  obtain_dep ⟨Q,pow,ff,states⟩ := panel
  obtainₛ G,fg,read := ⟪c ∈ N ↦ Y ∈ Q | ∃ j, entry_sat_l(c,j,f) ∧ entry_sat_l(j,Y,F)⟫ using pairs
  case total =>
    intro c hc
    obtain_dep ⟨j,hj,cj⟩ := fn.2.2 c hc
    obtain_dep ⟨Y,_,jy⟩ := ff.2.2 j hj
    exact ⟨Y,j,cj,jy⟩
  case unique =>
    rintro c _ Y V ⟨j,cj,jy⟩ ⟨k,ck,kv⟩
    exact ff.1.2 j Y V jy ((fn.1.2 c k j ck cj) ▸ kv)
  case bound => exact fun _ _ _ ⟨_,_,jy⟩ => ff.output_mem_of_pairMember jy
  refine ⟨G,⟨Q,pow,fg,?_⟩,?_⟩
  · intro c Y cy
    obtain_dep ⟨_,j,_,jy⟩ := (read c Y).mp cy
    exact states j Y jy
  rintro c j cj x ⟨Y,jy,xy⟩
  exact ⟨Y,(read c Y).mpr ⟨fn.input_mem_of_pairMember cj,j,cj,jy⟩,xy⟩

theoremₛ projections (jk : prod N J K) :
    ∃ f g, M.IsSetFunctionFromTo pairs f N J ∧ M.IsSetFunctionFromTo pairs g N K ∧
      ∀ j, M.mem j J → ∀ k, M.mem k K → ∀ c, KPair_d M c j k → ent c j f ∧ ent c k g := by
  obtainₛ f,ff,first := ⟪c ∈ N ↦ j ∈ J | ∃ k, kpair_sat_l(c,j,k)⟫ using pairs
  case total =>
    intro c hc
    obtain_dep ⟨j,_,k,_,key⟩ := (jk c).mp hc
    exact ⟨j,k,key⟩
  case unique => exact fun _ _ _ _ ⟨_,a⟩ ⟨_,b⟩ => (kpair_injective_l M a b).1
  case bound =>
    rintro c j hc ⟨k,ck⟩
    obtain_dep ⟨a,ha,_,_,key⟩ := (jk c).mp hc
    exact (kpair_injective_l M key ck).1 ▸ ha
  obtainₛ g,fg,second := ⟪c ∈ N ↦ k ∈ K | ∃ j, kpair_sat_l(c,j,k)⟫ using pairs
  case total =>
    intro c hc
    obtain_dep ⟨j,_,k,_,key⟩ := (jk c).mp hc
    exact ⟨k,j,key⟩
  case unique => exact fun _ _ _ _ ⟨_,a⟩ ⟨_,b⟩ => (kpair_injective_l M a b).2
  case bound =>
    rintro c k hc ⟨j,ck⟩
    obtain_dep ⟨_,_,b,hb,key⟩ := (jk c).mp hc
    exact (kpair_injective_l M key ck).2 ▸ hb
  refine ⟨f,g,ff,fg,?_⟩
  intro j hj k hk c key
  have hc := (jk c).mpr ⟨j,hj,k,hk,key⟩
  exact ⟨(first c j).mpr ⟨hc,k,key⟩,(second c k).mpr ⟨hc,j,key⟩⟩

theoremₛ common_rates (hw : M.IsOmega w) (fin : Finite_d pairs w K)
    (levels : ∀ i, M.mem i w → ∃ J I L, Trials_d pairs w J I L ∧
      ∀ D, ent i D B → ∃ F, Rates_d pairs A R z J L F D) : CommonRates_d pairs w A R z B K := by
  let ρ := (((((Definable.nilEnv w).push w).push A).push R).push z).push B
  let φ : UnarySchema 5 := {
    code := closedₛ commonRates_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have read C : φ.denote ρ C ↔ CommonRates_d pairs w A R z B C :=
    readₛ commonRates_sat_l pairs Z.1 (ρ.push C) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  apply (read K).mp
  refine ZF.finite_ind_l pairs zf hw φ ρ ?_ ?_ K fin
  · intro C empty
    obtain_dep ⟨i,_,hi⟩ := hw.1.1
    obtain_dep ⟨J,I,L,tr,_⟩ := levels i hi
    exact (read C).mpr (fun _ => ⟨J,I,L,tr,fun i h => (empty i h).elim⟩)
  intro C i U _ ih ins
  apply (read U).mpr
  intro sub
  obtain_dep ⟨J,I,L,left,old⟩ := (read C).mp ih (fun j h => sub j ((ins j).mpr (.inl h)))
  obtain_dep ⟨K',H,E,right,new⟩ := levels i (sub i ((ins i).mpr (.inr rfl)))
  obtainₛ N,jk := ⟪J × K'⟫ using pairs
  obtain_dep ⟨P,O,tr,blocks,wide⟩ := product_trials Z hw left right jk
  obtain_dep ⟨f,g,ff,fg,proj⟩ := projections Z jk
  refine ⟨N,P,O,tr,?_⟩
  intro l hl D edge
  rcases (ins l).mp hl with h | rfl
  · obtain_dep ⟨F,panel,freq⟩ := old l h D edge
    obtain_dep ⟨G,pg,send⟩ := reindex_panel Z panel ff
    refine ⟨G,pg,?_⟩
    intro x n xn
    exact first_frequency Z left right blocks wide (freq x n xn)
      (fun a ha hit b hb c key => send c a (proj a ha b hb c key).1 x hit)
  obtain_dep ⟨F,panel,freq⟩ := new D edge
  obtain_dep ⟨G,pg,send⟩ := reindex_panel Z panel fg
  refine ⟨G,pg,?_⟩
  intro x n xn
  exact second_frequency Z left right blocks wide (freq x n xn)
    (fun a ha b hb hit c key => send c b (proj a ha b hb c key).2 x hit)


end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
