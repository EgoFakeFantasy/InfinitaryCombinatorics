import Formalizations.UniversalNull.TupleCompatible
import Formalizations.UniversalNull.DenseRead
import Formalizations.UniversalNull.LabelValues

/-! The finite tuple of input labels gives a genuine regular map on
the label power. In particular all its old dense sets are met. -/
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
variable (hw : M.IsOmega w) (py : pow P w) (fe : Finite_d pairs w E)
    (index : TapeIndex_d M w E J)
variable (labels : Cond_order_d M K L K) (ha : M.mem a K) (great : ∀ t, M.mem t K → ent t a L)
    (rows : RowPower_d pairs E K L D V)
variable (sys : System_d pairs w P X K L a B R)
variable (ord : Cond_order_d M B R B) (top : ∀ p, M.mem p B → ent p b R)
    (names : FactorNames_d M B R A T t) (pool : Name_pool_d M B A t W)
    (step : Two_step_d M B R B b A T W C S) (dst : Cond_order_d M C S C)
    (ck : Check_d M b w Q)
local_alias "down" => Below_d M C S C
local_alias "cmp" => Cmp_d M C S C
include hw py fe index labels ha rows sys ord top names pool step dst ck in
theoremₛ tuple_occurrences (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (table : TupleTable_d pairs w P E J D L B R b A Q C I) : Occurrences_d M D V C S I := by
  refine ⟨?_,?_,?_,?_⟩
  · intro f hf
    obtain_dep ⟨y,hy,fy⟩ := tuple_positive Z hw py fe index labels ha rows sys ord top names pool step ck
      enum onto hf
    exact ⟨y,hy,(table f y).mpr ⟨hf,hy,fy⟩⟩
  · intro f hf g hg fg x hx fx
    exact (table g x).mpr ⟨hg,hx,tuple_raise Z labels rows sys step hf hg fg hx ((table f x).mp fx).2.2⟩
  · intro f hf g hg x hx y hy fx gy
    exact tuple_compatible Z hw py index labels rows sys ord names step ck enum onto hf hg hx hy
      ((table f x).mp fx).2.2 ((table g y).mp gy).2.2
  intro H dense x hx
  obtain_dep ⟨y,yx,f,hf,fh,fy⟩ := dense_rectangle Z ord names step dst ck enum onto (T := D) (E := H)
    (TupleTags_d pairs w P E J L)
    (fun {_} Z' ι inj all {_} gen {_ _ _ _} fact hr =>
      tuple_piece Z hw py fe index labels ha rows sys Z' ι inj all gen dense fact hr)
    (fun {_ _ _ _} hf lp tag => tuple_refine Z labels rows sys hf lp tag) hx
  exact ⟨y,yx.1,yx.2.2,f,hf,fh,(table f y).mpr ⟨hf,yx.1,fy⟩⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
