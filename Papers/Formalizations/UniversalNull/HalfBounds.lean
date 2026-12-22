import Formalizations.UniversalNull.HalfPart
import Formalizations.UniversalNull.RelativeDensity

/-! Concrete upper and lower witnesses for the half test. All
indices, errors and comparisons are internal to the ambient model. -/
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
variable {A₀ B₀ A₁ B₁ R₀ R₁ U₀ U₁ V₀ V₁ X₀ X₁ Y₀ Y₁ : M.Domain}
variable (hw : M.IsOmega w) (py : pow P w)

include hw
theoremₛ fits_tiny (fit : Fits_d pairs w X Y) (small : Tiny_d pairs w k Y) :
    Tiny_d pairs w k X := by
  obtain_dep ⟨n,hn,f,ff,tail⟩ := fit
  obtain_dep ⟨D,pd,i,hi,cost⟩ := small
  obtain_dep ⟨l,hl,nl,il⟩ := join_nat Z hw hn hi
  refine ⟨D,pd,l,hl,?_⟩
  intro m hm lm U A pu wa
  obtain_dep ⟨B,wb⟩ := words Z m Y
  exact weaker Z (cost m hm (fun x h => lm x (il x h)) U B pu wb) (CantorMass.refl Z D)
    (fits_words Z wa wb (fun x h => lm x (nl x h)) ff tail)

include py
theoremₛ fits_total (cx : Clopen_d M w P X) (cy : Clopen_d M w P Y) :
    Fits_d pairs w X Y ∨ Fits_d pairs w Y X := by
  obtain_dep ⟨n,hn,dx,dy⟩ := common Z hw cx cy
  obtain_dep ⟨A,wa⟩ := words Z n X
  obtain_dep ⟨B,wb⟩ := words Z n Y
  exact (CantorMass.total Z A B).imp (fits_of_words Z hw py hn cx cy dx dy wa wb)
    (fits_of_words Z hw py hn cy cx dy dx wb wa)

variable (cu : Clopen_d M w P U) (large : ¬ Tiny_d pairs w i U)
    (hj : M.mem j w) (ij : M.mem i j) (hk : M.mem k w) (jk : M.mem j k)
include large hj ij hk jk

theoremₛ half_of_thin (err : Error_d pairs w P k V)
    (cov : ∀ x, M.mem x s → M.mem x U → M.mem x V) (openU : Clopen_d M w P U) :
    AtMostHalf_d pairs w P U s := by
  intro l hl
  obtain_dep ⟨m,hm,lm,km⟩ := join_nat Z hw hl hk
  obtain_dep ⟨W,C,ew,cc,out⟩ := (meas_open Z hw py err.1).2 m hm
  obtainₛ X,cut := ⟪x ∈ U | x ∈ C⟫
  obtainₛ Y,off := ⟪x ∈ U | x ∉ X⟫
  have cx := clopen_inter Z hw openU cc cut
  have cy := clopen_diff Z hw openU cx off
  have split : TwoParts_d M U X Y := by
    refine ⟨fun x => ⟨fun h => Classical.byCases Or.inl
      (fun no => Or.inr ((off x).mpr ⟨h,no⟩)),fun h =>
        h.elim (fun a => ((cut x).mp a).1) (fun a => ((off x).mp a).1)⟩,
      fun x a b => ((off x).mp b).2 a⟩
  refine ⟨W,X,Y,error_weaken Z ew lm,cx,cy,split,?_,fun x h xu no => (cut x).mpr ⟨xu,(out x no).mp (cov x h xu)⟩⟩
  rcases fits_total Z hw py cx cy with yes|bad
  · exact yes
  obtain_dep ⟨T,et,un⟩ := error_add Z hw py hk jk err (error_weaken Z ew km)
  have tx : Tiny_d pairs w j X := by
    apply et.2 X cx
    intro x hx
    by_cases h : M.mem x W
    · exact (un x).mpr (.inr h)
    exact (un x).mpr (.inl ((out x h).mpr ((cut x).mp hx).2))
  exact (large (pair_cost Z hw hj ij tx (fits_tiny Z hw bad tx) (fun x => (split.1 x).mp))).elim

theoremₛ high_of_thick (err : Error_d pairs w P k V)
    (cov : ∀ x, M.mem x U → ¬ M.mem x V → M.mem x s) : ¬ AtMostHalf_d pairs w P U s := by
  intro small
  obtain_dep ⟨W,X,Y,ew,_,cy,split,fit,hit⟩ := small k hk
  obtain_dep ⟨T,et,un⟩ := error_add Z hw py hk jk err ew
  have ty : Tiny_d pairs w j Y := by
    apply et.2 Y cy
    intro x hx
    have xu := (split.1 x).mpr (.inr hx)
    apply Classical.byContradiction
    intro no
    exact split.2 x (hit x (cov x xu (fun h => no ((un x).mpr (.inl h)))) xu
      (fun h => no ((un x).mpr (.inr h)))) hx
  exact large (pair_cost Z hw hj ij (fits_tiny Z hw fit ty) ty (fun x => (split.1 x).mp))

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
