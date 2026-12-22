import Formalizations.UniversalNull.FilledCylinder
import Formalizations.UniversalNull.KeyRefinement

/-! A positive lower bound on one unary section. Incompatible filled
cylinders give upper bounds on the same section in payload coordinates. -/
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

section
variable (I₀ : kpair_convention_l.Interpretation M)
set_predicate KeyMass_d / keyMass_m (w k h s) bound in M using I₀ :=
  ⟪∃ P, Formula.satisfies_isPowerSet_iff(P,w) ∧ ¬ ∃ U, CantorMass.error_sat_l(w,P,h,U) ∧
    ∀ x ∈ P, ∀ y ∈ s, unary_sat_l(w,k,x,y) → x ∈ U⟫

set_predicate KeyCover_d / keyCover_m (w P k n i s U) in M using I₀ :=
  ⟪∀ x ∈ P, CantorMass.agree_sat_l(n,i,x) → ∀ y ∈ s, unary_sat_l(w,k,x,y) → x ∈ U⟫
end

variable (hw : M.IsOmega w) (random : Full_d pairs w P A T)
include hw random

theoremₛ key_mass (hs : M.mem s A) :
    ∃ k h, M.mem k w ∧ M.mem h w ∧ KeyMass_d pairs w k h s := by
  obtain ⟨ms,pos⟩ := (random.1 s).mp hs
  obtain_dep ⟨k,hk,n,hn,sn,X,pull,nx⟩ := positive_key Z hw random.2.1.1 ms.1 pos
  apply Classical.byContradiction
  intro none
  refine nx ⟨fun x hx => ((pull x).mp hx).1,?_⟩
  intro h hh
  apply Classical.byContradiction
  intro fail
  refine none ⟨k,h,hk,hh,P,random.2.1.1,?_⟩
  rintro ⟨U,err,cov⟩
  refine fail ⟨U,err.1,err.2,?_⟩
  intro x hx
  obtain_dep ⟨xp,y,ys,xy⟩ := (pull x).mp hx
  exact cov x xp y ys ⟨n,hn,sn,xy⟩

theoremₛ small_piece (hk : M.mem k w) (hn : M.mem n w)
    (hr : M.mem r w) (lr : M.mem l r) (hs : M.mem s A) (hu : M.mem u A)
    (apart : ¬ Cmp_d M A T A s u) (fill : Filled_d pairs w k n i r u) :
    ∃ E, Error_d pairs w P l E ∧ KeyCover_d pairs w P k n i s E := by
  have py := random.2.1.1
  obtain_dep ⟨Q,U,pq,err,dense⟩ := fill
  have eq := Z.1.eq_of_same_members Q P (fun x => (pq x).trans (py x).symm)
  subst Q
  obtainₛ X,cut := ⟪x ∈ s | x ∈ u⟫
  have ms := ((random.1 s).mp hs).1
  have nul : Null_d pairs w P X := by
    apply Classical.byContradiction
    intro big
    have hx := random.2.1.2.2.2.2 s hs u hu X cut big
    have sub := random.2.1.2.2.2.1 X hx
    exact apart ⟨X,⟨hx,proper Z hx,(sub s hs).mpr (fun y h => ((cut y).mp h).1)⟩,
      (sub u hu).mpr (fun y h => ((cut y).mp h).2)⟩
  obtain_dep ⟨j,sj,hj⟩ := hw.1.2 k hk
  obtain_dep ⟨Y,pull⟩ := pull_exists Z w P j k X
  obtain_dep ⟨V,op,light,sub⟩ := (pull_null Z hw py hj nul pull).2 r hr
  obtain_dep ⟨W,slice⟩ := slice_exists Z w P n i U
  obtain_dep ⟨m,sum,_⟩ := ZF.ordinalAddition_existsUnique zf pairs n ((hw.isOrdinal kp).mem hr)
  have thin := push_light Z hw py hn hr sum err.1.1 slice err.2
  have ew : Error_d pairs w P r W := ⟨push_open Z hw py hn slice err.1,
    fun B cl bw => soften Z (thin B cl bw) (add_ge Z hw hn hr sum) (fun _ h => h)⟩
  obtain_dep ⟨E,ee,un⟩ := error_add Z hw py hr lr ew ⟨op,light⟩
  refine ⟨E,ee,?_⟩
  intro x hx ix y ys xy
  obtain_dep ⟨t,ht,tx⟩ := strip Z hw py ix
  apply (un x).mpr
  by_cases tu : M.mem t U
  · exact .inl ((slice x).mpr ⟨hx,t,tu,tx⟩)
  have yu := dense t ht tu x hx tx y (ms.1 y ys) xy
  obtain_dep ⟨j',_,sj',xy'⟩ := xy
  have eq := Z.1.eq_of_same_members j' j (fun i => (sj' i).trans (sj i).symm)
  subst j'
  exact .inr (sub x ((pull x).mpr ⟨hx,y,(cut y).mpr ⟨ys,yu⟩,xy'⟩))

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
