import Formalizations.UniversalNull.CountThresholds
import Formalizations.UniversalNull.FiniteInterchange
import Formalizations.UniversalNull.MeanIndicator

/-! Recover the mean from the prices of the threshold events to within three digit units. -/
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
variable {w P X T R b D V k l m n i j q r f g h x y a c d s t : M.Domain}
variable {I U J F G H K A S z B E Y W L Q : M.Domain}
open Birth
variable {C O N v u o : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "fin" => Finite_d pairs w
local_alias "prod" => M.IsCartesianProduct pairs
variable {a₀ a₁ c₀ c₁ j₀ j₁ t₀ t₁ f₀ f₁ D₀ D₁ d₀ d₁ X₀ X₁ Y₀ Y₁ u₀ u₁ r₀ r₁ : M.Domain}
open Mesh
namespace Average
variable {hw : M.IsOmega w} {k₀ k₁ m₀ m₁ n₀ n₁ p₀ p₁ b₀ b₁ e₀ e₁ x₀ x₁ y₀ y₁ v₀ v₁ g₀ g₁ : M.Domain}
open YesMetaZFC.SetTheory.Internal
variable (pf : Profile_d pairs w J f) (n : Mesh Z hw)
variable (zero : ∀ m : Mesh Z hw, ent m.val (0 : Mesh Z hw).val a)
    (one : ∀ m : Mesh Z hw, ent m.val m.val b)
    (lines : ∀ i g, ent i g G → DigitLine_d M J f n.val i a b g)
    (p : Profiles_d pairs w n.val J G)
    (q' : Profiles_d pairs w J n.val R)
    (flip' : Transposed_d M n.val J G R)
variable (pr : Profile_d pairs w n.val h) (tr : Trials_d pairs w J L H)
    (ultra : FilterZF.Maximal_d (ℳ := M) L H)
    (hits : ∀ i, M.mem i n.val → ∀ r, ent i r h → ∃ y s, Limit_d pairs w H F y s ∧
      ValueEq_d M r s ∧ ∀ j, M.mem j J → (Exceeds_d M f n.val j i ↔ Vote_d M F y j))

include p pr ultra hits tr zero one lines in
theoremₛ means_of_lines : RowMeans_d pairs w n.val H h G := by
  intro i hi r g ir ig
  obtain_dep ⟨y,s,lim,eq,test⟩ := hits _ hi _ ir
  have eqg := (p _ hi).choose_spec.2.2 g ig
  subst g
  have pg := row_profile Z p hi
  obtain_dep ⟨u,mu⟩ := mean_exists Z hw tr pg
  have side (j : M.Domain) (hj : M.mem j J) (m : Mesh Z hw) :=
    endpoint_digit Z n zero one pg hj m (i := i) (f := f) (by
      have cut := lines _ _ (row_entry Z p hi)
      by_cases yes : Exceeds_d M f n.val j i
      · exact .inl ⟨yes,(cut _ _).mpr ⟨hj,.inl ⟨yes,rfl⟩⟩⟩
      exact .inr ⟨yes,(cut _ _).mpr ⟨hj,.inr ⟨yes,rfl⟩⟩⟩)
  have us := mean_indicator Z hw pg
    (fun j hj yes m => (side j hj m).1 ((test _ hj).mpr yes))
    (fun j hj no m => (side j hj m).2 (fun h => no ((test _ hj).mp h))) tr ultra mu lim
  have er : r = atVoter Z pr hi := (pr i hi).choose_spec.2.2 _ ir
  have hr : UnitReal_d pairs w r := er.symm ▸ voter_real Z pr hi
  have hs := real_limit Z hw tr ultra lim
  have hu := mean_real Z hw tr pg mu
  refine ⟨u,mu,from_near hr hu (1+1 : Mesh Z hw) ?_⟩
  exact fun m => (close_digit hr hs eq m).trans (close_digit hu hs us m).symm

include pr ultra hits in
theoremₛ mean_thresholds (mr : Mean_d pairs w H f r) :
    Near (digit (mean_real Z hw tr pf mr) n * n) (total Z pr n (fun _ h => h) n.small)
      (n+(n+n)) := by
  obtain_dep ⟨a,b,ha,hb,zero,one⟩ := endpoints Z (hw := hw)
  obtain_dep ⟨G,p,lines⟩ := digit_profiles Z ha hb J f n.val
  obtain_dep ⟨R,q',flip'⟩ := transpose_profiles Z p
  have means := means_of_lines Z n zero one lines p pr tr ultra hits
  have good := interchange Z p n pr tr ultra q' pf flip' means n.small mr n 0 (by
    intro j hj
    rw [count_thresholds Z pf n zero one lines p q' flip' hj]
    exact Near.refl _)
  rw [size_self,add_zero] at good
  exact good

end Average
end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
