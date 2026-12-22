import Formalizations.UniversalNull.ForestRow

/-! Internal induction on an arbitrary family of requirements selected
by separation. Only the finite set, not an external list, is needed.
The fixed-depth predicate supplies the schema for finite_ind_l. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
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

variable (M : Structure.{u}) in
set_predicate Reached_d / reached_m (K I H) bound in M := ⟪K ⊆ I → K ∈ H⟫

theoremₛ finite_requirements (hw : M.IsOmega w) (fin : Finite_d pairs w I)
    (power : M.IsPowerSetOf U I) {good : M.Domain → Prop}
    (spec : ∀ K, M.mem K H ↔ M.mem K U ∧ good K)
    (empty : ∀ K, (∀ x, ¬ M.mem x K) → good K)
    (step : ∀ K i L, M.MemberSubset K I → M.mem i I → good K →
      (∀ x, M.mem x L ↔ M.mem x K ∨ x = i) → good L) : good I := by
  let ρ := ((Definable.nilEnv w).push H).push I
  let φ : UnarySchema 2 := {code := closedₛ[reached_m_freeClosed] reached_m}
  have read K : φ.denote ρ K ↔ Reached_d M K I H := readₛ reached_sat_l M (ρ.push K)
  suffices h : φ.denote ρ I from ((spec I).mp ((read I).mp h (fun _ x => x))).2
  refine ZF.finite_ind_l pairs zf hw φ ρ ?_ ?_ I fin
  · exact fun K e => (read K).mpr fun sub => (spec K).mpr ⟨(power K).mpr sub,empty K e⟩
  intro K i L _ ih ins
  apply (read L).mpr
  intro sub
  have ki : M.MemberSubset K I := fun x hx => sub x ((ins x).mpr (.inl hx))
  exact (spec L).mpr ⟨(power L).mpr sub,step K i L ki (sub i ((ins i).mpr (.inr rfl)))
    ((spec K).mp ((read K).mp ih ki)).2 ins⟩

theoremₛ change_label (ord : Cond_order_d M T R T) (row : fn f I T)
    (hi : M.mem i I) (ia : ent i a f) (hc : M.mem c T) (ca : ent c a R) :
    ∃ g, fn g I T ∧ RowLe_d M I R g f ∧ ent i c g ∧
      ∀ j, j ≠ i → ∀ d, ent j d f → ent j d g := by
  obtainₛ g,gn,read := ⟪j ∈ I ↦ d ∈ T | (j = i ∧ d = c) ∨ (j ≠ i ∧ entry_sat_l(j,d,f))⟫ using pairs
  case total =>
    intro j hj
    by_cases eq : j = i
    · exact ⟨c,.inl ⟨eq,rfl⟩⟩
    obtain_dep ⟨d,_,jd⟩ := row.2.2 j hj
    exact ⟨d,.inr ⟨eq,jd⟩⟩
  case unique =>
    intro j _ d e jd je
    rcases jd with ⟨eq,rfl⟩ | ⟨ne,jd⟩
    · exact ((je.resolve_right fun h => h.1 eq).2).symm
    exact row.1.2 j d e jd (je.resolve_left fun h => ne h.1).2
  case bound =>
    rintro j d _ (⟨_,rfl⟩ | ⟨_,jd⟩)
    · exact hc
    exact row.output_mem_of_pairMember jd
  refine ⟨g,gn,?_,(read i c).mpr ⟨hi,.inl ⟨rfl,rfl⟩⟩,
    fun j ne d jd => (read j d).mpr ⟨row.input_mem_of_pairMember jd,.inr ⟨ne,jd⟩⟩⟩
  intro j _ d e jd je
  rcases ((read j d).mp jd).2 with ⟨rfl,rfl⟩ | ⟨_,h⟩
  · exact row.1.2 _ _ _ ia je ▸ ca
  exact row.1.2 j d e h je ▸ ord.refl d (row.output_mem_of_pairMember h)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
