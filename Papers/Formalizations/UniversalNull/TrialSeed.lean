import Formalizations.UniversalNull.TrialAccuracy

/-! With no tests, repeat one ultrafilter as often as the requested
numerator. Zero is represented by the empty trial. -/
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

theoremₛ repeat_at (hw : M.IsOmega w) (cp : ∀ l, M.mem l w → ∀ j, KPair_d M j l U → M.mem j J ∧ ent j U F) (au : M.mem a U) (k : Mesh Z hw) :
    ∃ D, M.MemberSubset D J ∧ M.Equinumerous pairs k.val D ∧ ∀ j, M.mem j D → Vote_d M F a j := by
  let K := k.val
  have kw := (hw.isOrdinal kp).transitive.memberSubset k.mem
  obtainₛ g,fg,read := ⟪i ∈ K ↦ j ∈ J | kpair_sat_l(j,i,U)⟫ using pairs
  case total => exact fun i _ => (pairs).total i U
  case unique => exact fun _ _ _ _ p q => kpair_unique_l M Z.1 p q
  case bound => exact fun i j h p => (cp i (kw i h) j p).1
  obtainₛ D,ran := ⟪ranₛ(g)⟫
  have dj : M.MemberSubset D J := fun j h => ((ran j).mp h).elim fun _ ij => fg.output_mem_of_pairMember ij
  refine ⟨D,dj,ZF.equinumerous_of_cardinalLessOrEqual zf pairs ?_ (family_size Z fg ran),?_⟩
  · refine ⟨g,⟨fg.1,fg.2.1,?_⟩,?_⟩
    · intro i hi
      obtain ⟨j,_,ij⟩ := fg.2.2 i hi
      exact ⟨j,(ran j).mpr ⟨i,ij⟩,ij⟩
    exact fun i l j ij lj => (kpair_injective_l M ((read i j).mp ij).2 ((read l j).mp lj).2).1
  intro j hj
  obtain ⟨i,ij⟩ := (ran j).mp hj
  obtain ⟨hi,p⟩ := (read i j).mp ij
  exact ⟨U,(cp i (kw i hi) j p).2,au⟩

theoremₛ repeat_vote (hw : M.IsOmega w) (all : Copies_d pairs w A R z J F)
    (st : State_d pairs A R z U) (au : M.mem a U) (k : Mesh Z hw) :
    ∃ D, M.MemberSubset D J ∧ M.Equinumerous pairs k.val D ∧ ∀ j, M.mem j D → Vote_d M F a j :=
  repeat_at Z hw (fun i hi => all.2 i hi U st) au k

theoremₛ voters_of_price (hw : M.IsOmega w) (alg : BooleanZF.Boolean_d pairs A R z)
    (pr : Probability_d pairs w A R z f) (all : Copies_d pairs w A R z J F) :
    ∀ a, M.mem a A → ∀ r, ent a r f → NonzeroValue_d M r →
      ∃ U, M.mem a U ∧ ∀ l, M.mem l w → ∀ j, KPair_d M j l U → M.mem j J ∧ ent j U F := by
  rintro a ha r ar ⟨n,k,nk,i,ik⟩
  obtain ⟨U,st,au⟩ := state_through Z hw ((boolean_iff Z).mpr alg).1 ha
    (fun eq => (pr.2.1 _ _ ar).2.1 eq _ _ nk _ ik)
  exact ⟨U,au,fun l hl => all.2 l hl U st⟩

theoremₛ charge_seed_trial (hw : M.IsOmega w) (pr : Charge_d pairs w A R z f)
    (voters : ∀ a, M.mem a A → ∀ r, ent a r f → NonzeroValue_d M r →
      ∃ U, M.mem a U ∧ ∀ l, M.mem l w → ∀ j, KPair_d M j l U → M.mem j J ∧ ent j U F)
    (empty : ∀ x, ¬ M.mem x E) : FitsTests_d pairs w A R J F f E := by
  refine ⟨_,(0 : Mesh Z hw).mem,?_⟩
  intro m hm a ha
  let n : Mesh Z hw := ⟨m,hm⟩
  obtain ⟨_,_,ff⟩ := pr.1
  obtain ⟨r,_,ar⟩ := ff.2.2 _ ha
  let k := digit (pr.2.1 _ _ ar).1 n
  have exists_trial : ∃ D, M.MemberSubset D J ∧ M.Equinumerous pairs k.val D ∧
      ∀ j, M.mem j D → Vote_d M F a j := by
    by_cases hit : ∃ i, M.mem i k.val
    · obtain ⟨U,au,cp⟩ := voters _ ha _ ar ⟨_,_,digit_entry (pr.2.1 _ _ ar).1 n,hit⟩
      exact repeat_at Z hw cp au k
    exact ⟨k.val,fun i h => (hit ⟨i,h⟩).elim,k.self.2,fun i h => (hit ⟨i,h⟩).elim⟩
  obtain ⟨D,dj,eq,yes⟩ := exists_trial
  have fd := small_of_size (a := k) eq
  refine ⟨D,dj,fd,yes,(charge_accurate_iff Z pr ar n 0 fd).mpr ?_,fun x hx => (empty x hx).elim⟩
  rw [size_eq fd eq]
  exact Near.refl _

theoremₛ seed_trial (hw : M.IsOmega w) (alg : BooleanZF.Boolean_d pairs A R z)
    (pr : Probability_d pairs w A R z f) (all : Copies_d pairs w A R z J F)
    (empty : ∀ x, ¬ M.mem x E) : FitsTests_d pairs w A R J F f E :=
  charge_seed_trial Z hw (charge_of_price Z pr) (voters_of_price Z hw alg pr all) empty

end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
