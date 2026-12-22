import Formalizations.UniversalNull.KeyMass

/-! Summing the errors at all terminals. The injection may be chosen
before taking the forcing extension. Only the covers are chosen here. -/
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

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate CoverAt_d / coverAt_m (U j J s n k P w) bound in M using I₀ :=
  ⟪∃ i l, entry_sat_l(i,j,J) ∧ Formula.satisfies_isSuccessor_iff(l,j) ∧
    CantorMass.error_sat_l(w,P,l,U) ∧ keyCover_sat_l(w,P,k,n,i,s,U)⟫

theoremₛ key_series (hw : M.IsOmega w) (py : pow P w) (hh : M.mem h w)
    (mass : KeyMass_d pairs w k h s) (power : pow I n)
    (unique : ∀ i i' j, ent i j J → ent i' j J → i = i')
    (late : ∀ i j, ent i j J → ¬ M.mem j h)
    (pieces : ∀ i, M.mem i I → ∃ j l U, M.mem j w ∧ ent i j J ∧ M.SuccessorOf l j ∧
      Error_d pairs w P l U ∧ KeyCover_d pairs w P k n i s U) : False := by
  obtainₛ Q,pq := ⟪𝒫(P)⟫
  obtainₛ A,cut := ⟪j ∈ w | ∃ i ∈ I, entry_sat_l(i,j,J) ∧
    ∃ l U, Formula.satisfies_isSuccessor_iff(l,j) ∧ CantorMass.error_sat_l(w,P,l,U) ∧
      keyCover_sat_l(w,P,k,n,i,s,U)⟫ using pairs
  let ρ := ((((((Definable.nilEnv w).push w).push P).push k).push n).push s).push J
  let φ : BinarySchema 6 := {code := closedₛ[coverAt_m_freeClosed] coverAt_m}
  have rel j U : φ.denote ρ j U ↔ CoverAt_d pairs U j J s n k P w :=
    readₛ coverAt_sat_l pairs Z.1 ((ρ.push j).push U)
  obtain_dep ⟨F,ff,choose⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := A) (Y := Q) (by
    intro j hj
    obtain_dep ⟨_,i,_,ij,l,U,sl,err,hit⟩ := (cut j).mp hj
    exact ⟨U,(pq U).mpr err.1.1,(rel j U).mpr ⟨i,l,ij,sl,err,hit⟩⟩)
  have get j U (ju : ent j U F) := (rel j U).mp (choose j U ju)
  have series : Series pairs w P F := by
    refine ⟨fun j U V _ => ff.1.2 j U V,?_,?_⟩
    · intro j U _ ju
      obtain_dep ⟨_,_,_,_,err,_⟩ := get j U ju
      exact err.1
    intro j l U _ sl _ ju
    obtain_dep ⟨_,m,_,sm,err,_⟩ := get j U ju
    exact sm.eq Z.1 sl ▸ err.2
  obtain_dep ⟨V,op,thin,cover⟩ := small_tail Z hw py series hh
  obtain_dep ⟨P',pp,large⟩ := mass
  have eq := Z.1.eq_of_same_members P' P (fun x => (pp x).trans (py x).symm)
  subst P'
  refine large ⟨V,⟨op,thin⟩,?_⟩
  intro x hx y hy xy
  obtainₛ i,word := ⟪d ∈ n | d ∈ x⟫
  have hi := (power i).mpr (fun d h => ((word d).mp h).1)
  have ix : Agree_d M n i x := fun d hd =>
    ⟨fun h => ((word d).mp h).2,fun h => (word d).mpr ⟨hd,h⟩⟩
  obtain_dep ⟨j,l,U,hj,ij,sl,err,hit⟩ := pieces i hi
  obtain_dep ⟨E,_,je⟩ := ff.2.2 j ((cut j).mpr ⟨hj,i,hi,ij,l,U,sl,err,hit⟩)
  obtain_dep ⟨i',_,ij',_,_,cell⟩ := get j E je
  have eq := unique i' i j ij' ij
  subst i'
  exact (cover x).mpr ⟨j,hj,late i j ij,E,je,cell x hx ix y hy xy⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
