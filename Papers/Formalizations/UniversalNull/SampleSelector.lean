import Formalizations.UniversalNull.SampleSchedule

/-! The first missing bit chooses a format independently of the panel
index. The selector and its frequencies are fixed before the finite
set of formats is chosen. -/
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
variable (M : Structure.{u})
set_predicate Selects_d / selects_m (w C F) in M :=
  ⟪∀ j ∈ C, ∀ i ∈ w, vote_sat_l(F,i,j) ↔ i ⊆ j ∧ i ∉ j⟫

set_predicate RouteAt_d / routeAt_m (K g c V) in M :=
  ⟪∀ j a, kpair_sat_l(c,j,a) → ∀ i ∈ K, i ⊆ j → i ∉ j →
    ∀ F, entry_sat_l(i,F,g) → entry_sat_l(a,V,F)⟫
end

variable (K₀ : kpair_convention_l.Interpretation M) in
set_predicate RoutedState_d / routedState_m (A R z K g c V) in M using K₀ :=
  ⟪state_sat_l(A,R,z,V) ∧ routeAt_sat_l(K,g,c,V)⟫

theoremₛ selector (hw : M.IsOmega w) :
    ∃ C H E F, Trials_d pairs w C H E ∧ Selects_d M w C F ∧
      ∀ i, M.mem i w → ∃ n, M.mem n w ∧ Frequent_d pairs E F n i := by
  obtainₛ C,pc := ⟪𝒫(w)⟫
  obtain_dep ⟨H,E,tr,levels,filt⟩ := cube_trials Z hw pc
  obtainₛ F,fn,read := ⟪j ∈ C ↦ Y ∈ C | ∀ i, i ∈ Y ↔ i ∈ w ∧ i ⊆ j ∧ i ∉ j⟫ using pairs
  case total =>
    intro j _
    obtainₛ Y,cut := ⟪i ∈ w | i ⊆ j ∧ i ∉ j⟫
    exact ⟨Y,cut⟩
  case unique => exact fun _ _ Y U a b => Z.1.eq_of_same_members Y U fun i => (a i).trans (b i).symm
  case bound => exact fun _ Y _ h => (pc Y).mpr (fun i hi => ((h i).mp hi).1)
  have sel : Selects_d M w C F := by
    intro j hj i hi
    constructor
    · rintro ⟨Y,jy,iy⟩
      exact ((((read j Y).mp jy).2 i).mp iy).2
    intro h
    obtain_dep ⟨Y,_,jy⟩ := fn.2.2 j hj
    exact ⟨Y,jy,(((read j Y).mp jy).2 i).mpr ⟨hi,h⟩⟩
  exact ⟨C,H,E,F,tr,sel,fun i hi => cylinder_frequency Z hw pc levels filt hi
    (fun j hj ij no => (sel j hj i hi).mpr ⟨ij,no⟩)⟩

theoremₛ route_panel (hw : M.IsOmega w) (sub : M.MemberSubset K w)
    (inh : ∃ i, M.mem i K)
    (panels : ∀ i, M.mem i K → ∃ F, ent i F g ∧ (∀ G, ent i G g → F = G) ∧
      Panel_d pairs A R z J F)
    (prod' : prod N C J) :
    ∃ G, Panel_d pairs A R z N G ∧
      ∀ i, M.mem i K → ∀ F, ent i F g → ∀ x j a c, M.mem c N → KPair_d M c j a →
        M.MemberSubset i j → ¬ M.mem i j → Vote_d M F x a → Vote_d M G x c := by
  obtainₛ Q,pow := ⟪𝒫(A)⟫
  let ρ := (((((Definable.nilEnv w).push A).push R).push z).push K).push g
  let φ : BinarySchema 5 := {
    code := closedₛ routedState_m (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have read c V : φ.denote ρ c V ↔ RoutedState_d pairs A R z K g c V :=
    readₛ routedState_sat_l pairs Z.1 ((ρ.push c).push V) (.bound 6) (.bound 5) (.bound 4)
      (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨G,fn,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := N) (Y := Q) (by
    intro c hc
    obtain_dep ⟨j,_,a,ha,key⟩ := (prod' c).mp hc
    have pick : ∃ i, M.mem i K ∧ ∀ l, M.mem l K → M.MemberSubset l j → ¬ M.mem l j → i = l := by
      by_cases h : ∃ i, M.mem i K ∧ M.MemberSubset i j ∧ ¬ M.mem i j
      · obtain_dep ⟨i,hi,ij,no⟩ := h
        refine ⟨i,hi,?_⟩
        intro l hl lj miss
        rcases (hw.isOrdinal kp).compare_eq_l Z.1 (sub i hi) (sub l hl) with eq | lt | gt
        · exact eq
        · exact (no (lj i lt)).elim
        exact (miss (ij l gt)).elim
      obtain_dep ⟨i,hi⟩ := inh
      exact ⟨i,hi,fun l hl lj miss => (h ⟨l,hl,lj,miss⟩).elim⟩
    obtain_dep ⟨i,hi,only⟩ := pick
    obtain_dep ⟨F,_,uniq,_,_,ff,states⟩ := panels i hi
    obtain_dep ⟨V,_,av⟩ := ff.2.2 a ha
    have st := states a V av
    refine ⟨V,(pow V).mpr st.1.1,(read c V).mpr ⟨st,?_⟩⟩
    intro j' a' key' l hl lj miss H lh
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M key' key
    exact (uniq H ((only l hl lj miss).symm ▸ lh)) ▸ av)
  have get c V cv := (read c V).mp (law c V cv)
  refine ⟨G,⟨Q,pow,fn,fun c V cv => (get c V cv).1⟩,?_⟩
  rintro i hi F if' x j a c hc key ij no ⟨U,au,xu⟩
  obtain_dep ⟨V,_,cv⟩ := fn.2.2 c hc
  obtain_dep ⟨F',_,uniq,_,_,ff,_⟩ := panels i hi
  have av := (get c V cv).2 j a key i hi ij no F if'
  have eq := uniq F if'
  subst F'
  exact ⟨V,cv,(ff.1.2 a U V au av) ▸ xu⟩


end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
