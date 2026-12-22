import Formalizations.UniversalNull.SampleCopies

/-! Realize every finite collection of prescribed frequency bounds in
a single finite trial on the fixed set of voters. -/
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
set_predicate Due_d / due_m (w B E F K t x k) in M using K₀ :=
  ⟪kpair_sat_l(t,x,k) ∧ ∃ i ∈ K, boundAt_sat_l(w,B,E,F,i,x,k)⟫

set_predicate MeetsRates_d / meetsRates_m (w B E F G K X U) in M using K₀ :=
  ⟪∀ t ∈ X, ∀ x k, Due_d(w,B,E,F,K,t,x,k) → enough_sat_l(G,k,x,U)⟫

set_predicate JointBounds_d / jointBounds_m (w B E F G K O X) in M using K₀ :=
  ⟪∃ W ∈ O, ∀ U ∈ W, MeetsRates_d(w,B,E,F,G,K,X,U)⟫

set_predicate TrialSpace_d / trialSpace_m (w J I) in M using K₀ :=
  ⟪∀ U, U ∈ I ↔ U ⊆ J ∧ finite_sat_l(w,U) ∧ ∃ j, j ∈ U⟫
end

theoremₛ joint_bounds (hw : M.IsOmega w) (tr : Trials_d pairs w N P O)
    (freq : ∀ i, M.mem i K → ∀ x k, BoundAt_d pairs w B E F i x k → Frequent_d pairs O G k x)
    (fin : Finite_d pairs w X) : JointBounds_d pairs w B E F G K O X := by
  let ρ := (((((((Definable.nilEnv w).push w).push B).push E).push F).push G).push K).push O
  let φ : UnarySchema 7 := {
    code := closedₛ jointBounds_m (.bound 7) (.bound 6) (.bound 5) (.bound 4)
      (.bound 3) (.bound 2) (.bound 1) .newest }
  have read X : φ.denote ρ X ↔ JointBounds_d pairs w B E F G K O X :=
    readₛ jointBounds_sat_l pairs Z.1 (ρ.push X) (.bound 7) (.bound 6) (.bound 5) (.bound 4)
      (.bound 3) (.bound 2) (.bound 1) .newest
  apply (read X).mp
  refine ZF.finite_ind_l pairs zf hw φ ρ ?_ ?_ X fin
  · exact fun Y empty => (read Y).mpr ⟨P,tr.2.1.2.1,fun _ _ t h => (empty t h).elim⟩
  intro Y t D _ ih ins
  apply (read D).mpr
  obtain_dep ⟨W,wo,old⟩ := (read Y).mp ih
  by_cases hit : ∃ x k, Due_d pairs w B E F K t x k
  · obtain_dep ⟨x,k,key,i,hi,req⟩ := hit
    obtain_dep ⟨V,vo,new⟩ := freq i hi x k req
    obtain_dep ⟨H,ho,hw',hv⟩ := tr.2.1.2.2.2 W V wo vo
    refine ⟨H,ho,?_⟩
    intro U uh s hs y l h
    rcases (ins s).mp hs with sy | rfl
    · exact old U (hw' U uh) s sy y l h
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M key h.1
    exact new U (hv U uh)
  refine ⟨W,wo,?_⟩
  intro U uw s hs x k h
  rcases (ins s).mp hs with sy | rfl
  · exact old U uw s sy x k h
  exact (hit ⟨x,k,h⟩).elim

theoremₛ realize_bounds (hw : M.IsOmega w) (sch : Schedule_d pairs w A R z B)
    (tr : Trials_d pairs w C H E) (sel : Selects_d M w C F)
    (all : Copies_d pairs w A R z J G) (space : TrialSpace_d pairs w J I)
    (small : Finite_d pairs w K) (sub : M.MemberSubset K w)
    (fin : Finite_d pairs w X) :
    ∃ U, M.mem U I ∧ MeetsRates_d pairs w B E F G K X U := by
  obtain_dep ⟨o,_,ho⟩ := hw.1.1
  obtainₛ Y,single := ⟪{o}⟫
  obtainₛ L,un := ⟪K ∪ Y⟫
  have sy : Finite_d pairs w Y := by
    obtainₛ D,empty := ⟪∅[M]⟫
    exact ZF.finite_insert_l pairs zf hw (ZF.finite_empty_l pairs zf hw empty) (a := o)
      (fun i => (single i).trans ⟨Or.inr,fun h => h.elim (fun m => (empty i m).elim) id⟩)
  have lw : M.MemberSubset L w := fun i h => ((un i).mp h).elim (sub i)
    (fun m => ((single i).mp m).symm ▸ ho)
  obtain_dep ⟨N,P,O,T,tp,pt,freq⟩ := weighted Z hw sch tr sel
    (ZF.finite_union_l pairs zf hw small sy un) lw ⟨o,(un o).mpr (.inr ((single o).mpr rfl))⟩
  obtain_dep ⟨W,wo,ok⟩ := joint_bounds Z hw tp freq fin
  obtain_dep ⟨U,uw⟩ := tp.2.2 W wo
  obtain ⟨un',fu,inh⟩ := tp.1 U (tp.2.1.1 W wo U uw)
  obtain_dep ⟨V,vj,fv,has,keep⟩ := copy_trial Z hw all pt un' fu inh
  refine ⟨V,(space V).mpr ⟨vj,fv,has⟩,?_⟩
  rintro t ht x k ⟨key,i,hi,req⟩
  exact keep x k (ok U uw t ht x k ⟨key,i,(un i).mpr (.inl hi),req⟩)


end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
