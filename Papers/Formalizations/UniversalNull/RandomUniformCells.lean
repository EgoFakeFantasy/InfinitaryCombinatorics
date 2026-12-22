import Formalizations.UniversalNull.RandomCompletion
import Formalizations.UniversalNull.ForestProbability

/-! Simultaneously decide finitely many measurable tests at a common depth
outside a single open error, with arbitrary internal precision. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}

variable {A B C E F G H I J K L S U W Y v u z : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs

open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
variable {N O e o : M.Domain}

open InfinitaryCombinatorics.Formalizations.UniversalNull.Insertion
open Guardrail.Prediction
open YesMetaZFC.SetTheory.Internal

open InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
variable {Q M' E' I' J' L' U' V' W' Y' : M.Domain}

variable (M : Structure.{u}) in
set_predicate UniformCells_d / uniformCells_m (P T U n) in M :=
  ⟪∀ X ∈ T, ∀ x ∈ X, x ∉ U → ∀ y ∈ P, y ∉ U → CantorMass.agree_sat_l(n,x,y) → y ∈ X⟫

variable (K₀ : kpair_convention_l.Interpretation M) in
set_predicate ApproxFamily_d / approxFamily_m (w P T) in M using K₀ :=
  ⟪(∀ X ∈ T, CantorMass.meas_sat_l(w,P,X)) → ∀ i ∈ w,
    ∃ U, CantorMass.error_sat_l(w,P,i,U) ∧ ∃ n ∈ w, uniformCells_sat_l(P,T,U,n)⟫

theoremₛ uniform_cells (hw : M.IsOmega w) (py : pow P w)
    (fin : Finite_d pairs w T) : ApproxFamily_d pairs w P T := by
  let ρ := ((Definable.nilEnv w).push w).push P
  let φ : UnarySchema 2 := {
    code := closedₛ approxFamily_m (.bound 2) (.bound 1) .newest }
  have read A : φ.denote ρ A ↔ ApproxFamily_d pairs w P A :=
    readₛ approxFamily_sat_l pairs Z.1 (ρ.push A) (.bound 2) (.bound 1) .newest
  apply (read T).mp
  refine ZF.finite_ind_l pairs zf hw φ ρ ?_ ?_ T fin
  · intro A empty
    apply (read A).mpr
    intro _ i hi
    obtain_dep ⟨U,err,_⟩ := empty_error Z hw P i
    exact ⟨U,err,i,hi,fun X h => (empty X h).elim⟩
  intro A X B _ ih ins
  apply (read B).mpr
  intro meas i hi
  obtain_dep ⟨j,s,hj⟩ := hw.1.2 i hi
  obtain_dep ⟨U,err,n,hn,old⟩ := (read A).mp ih
    (fun Y h => meas Y ((ins Y).mpr (.inl h))) j hj
  obtain_dep ⟨V,C,ev,cl,away⟩ := (meas X ((ins X).mpr (.inr rfl))).2 j hj
  obtain_dep ⟨m,hm,dec⟩ := cl.2
  obtain_dep ⟨l,hl,nl,ml⟩ := join_nat Z hw hn hm
  obtain_dep ⟨W,ew,un⟩ := error_add Z hw py hj s.predecessor_mem err ev
  refine ⟨W,ew,l,hl,?_⟩
  intro Y hy x hx nx y yp ny eq
  rcases (ins Y).mp hy with ha | rfl
  · exact old Y ha x hx (fun h => nx ((un x).mpr (.inl h))) y yp
      (fun h => ny ((un y).mpr (.inl h))) (trim nl eq)
  exact (away y (fun h => ny ((un y).mpr (.inr h)))).mpr
    (dec x ((away x (fun h => nx ((un x).mpr (.inr h)))).mp hx) y yp (trim ml eq))

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
