import Formalizations.UniversalNull.FindOpponent
import Formalizations.UniversalNull.NoOpposition
import Formalizations.UniversalNull.EventClosure

/-! The regular values of sample conditions are dense below
the nonzero fixed elements of the joint action. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.Internal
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
variable {N O C e o u v : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
variable {α β γ δ : M.Domain}
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
open InfinitaryCombinatorics.Formalizations.UniversalNull.Support
open RandomInput Insertion
variable {f₁ f₂ f₃ g₁ g₂ g₃ H₁ H₂ H₃ h₁ h₂ h₃ u₁ u₂ u₃ π ψ : M.Domain}
variable {a₀ a₁ c₀ c₁ k₀ k₁ i₀ i₁ n₀ n₁ x₀ x₁ y₀ y₁ : M.Domain}
variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hw : M.IsOmega w) (py : pow P w) (sys : System_d pairs w P X K L a B R)
    (ord : Cond_order_d M B R B) (top : ∀ p, M.mem p B → ent p b R)
    (names : FactorNames_d M B R A T t) (pool : Name_pool_d M B A t W)
    (step : Two_step_d M B R B b A T W C S)
    (big : Cond_order_d M C S C) (reg : Forest.Regular_d M C S D V z)
    (fixed : ∀ f g, Reorders_d M w P B R f g → ent b b g)
    (fam : Family_d pairs w P X F) (book : SpatialBook_d pairs w P F π)
    (labels : Cond_order_d M K L K) (great : ∀ p, M.mem p K → ent p a L)
    (tapes : UnaryBook_d pairs w P F π)
    (group : JointAction_d pairs w P X π B R b A T C D V F G ψ)
    (inv : ∀ h, M.mem h G → ent Y Y h)
variable (ck : Check_d M b w Q)
    (table : LabelTable_d pairs w P K L B R b A Q C H)
    (occ : Occurrences_d M K L C S H) (ff : fn J K D)
    (read : ∀ d X, ent d X J ↔ M.mem d K ∧ EventClosure_d M C S H d X)

include Z reg in
theoremₛ gap_below (hy : M.mem Y D) (hx : M.mem x C) (no : ¬ M.mem x Y) :
    ∃ y, Below_d M C S C y x ∧ AvoidsEvent_d M S Y y := by
  have op := (reg.1 Y).mp hy
  apply Classical.byContradiction
  intro miss
  apply no
  apply op.2.2 x hx (proper Z hx)
  intro y yx
  apply Classical.byContradiction
  intro none
  exact miss ⟨y,yx,fun v vy vyl => none ⟨v,⟨(op.1 v vy).1,(op.1 v vy).2,vyl⟩,vy⟩⟩

include Z enum onto hw py sys ord top names pool step big reg fam labels great tapes group inv
  ck table occ ff read in
theoremₛ sample_density (hy : M.mem Y D) (nz : Y ≠ z) :
    ∃ d, M.mem d K ∧ ∃ E, ent d E J ∧ E ≠ z ∧ ent E Y V := by
  obtain_dep ⟨v,vy⟩ := nonempty_open Z reg nz
  apply Classical.byContradiction
  intro none
  apply no_opposition Z enum onto hw py sys ord top names pool step big reg fam labels great tapes
    group inv hy vy
  intro d hd r hr
  obtain_dep ⟨E,he,de⟩ := ff.2.2 d hd
  have cl := ((read d E).mp de).2
  obtain_dep ⟨u,hu,du⟩ := occ.1 d hd
  have ne : E ≠ z := fun eq => reg.2.1 u (eq ▸ occurrence_mem big cl hu du)
  have bad : ∃ x, M.mem x E ∧ ¬ M.mem x Y := by
    apply Classical.byContradiction
    intro no
    exact none ⟨d,hd,E,de,ne,(reg.2.2 E Y).mpr ⟨he,hy,
      fun x xe => Classical.byContradiction fun h => no ⟨x,xe,h⟩⟩⟩
  obtain_dep ⟨x,xe,no⟩ := bad
  obtain ⟨hx,dense⟩ := (cl x).mp xe
  obtain_dep ⟨y,yx,avoid⟩ := gap_below Z reg hy hx no
  obtain_dep ⟨a₀,ay,j,hj,dj,aj⟩ := dense y yx
  exact find_opponent Z enum onto hw py sys ord names step big labels ck ((reg.1 Y).mp hy)
    hd hr hj ((table d j).mp dj).2.2 ⟨ay.1,ay.2.1,aj⟩
    (fun l ly la => avoid l ly (big.trans l a₀ y (((reg.1 Y).mp hy).1 l ly).1 ay.1 yx.1 la ay.2.2))

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
