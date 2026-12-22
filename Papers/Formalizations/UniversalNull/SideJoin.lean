import Formalizations.UniversalNull.SidePartition
import Formalizations.UniversalNull.FiniteRequirements

/-! Finite gluing of decisions in the ground model, including internally
finite partitions of nonstandard size. -/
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

section
variable (M : Structure.{u})
set_predicate MergedSide_d / mergedSide_m (B R b w Y p i H) in M :=
  ⟪∀ U, Formula.satisfies_isUnion_iff(U,H) → (∃ x, x ∈ H) →
    forceSide_sat_l(B,R,b,w,Y,U,p,i)⟫
end

include enum onto hw py ord top names step big reg in
theoremₛ side_join (hy : M.mem Y D) (hp : M.mem p B) (fh : fin H)
    (cl : ∀ I, M.mem I H → Clopen_d M w P I)
    (apart : ∀ I J x, M.mem I H → M.mem J H → M.mem x I → M.mem x J → I = J)
    (dec : ∀ I, M.mem I H → ForceSide_d M B R b w Y I p i)
    (un : M.IsUnionOf U H) (ne : ∃ x, M.mem x H) : ForceSide_d M B R b w Y U p i := by
  obtainₛ Q,powH := ⟪𝒫(H)⟫
  obtainₛ X',read := ⟪H' ∈ Q | mergedSide_sat_l(B,R,b,w,Y,p,i,H')⟫
  suffices good : MergedSide_d M B R b w Y p i H from good U un ne
  refine finite_requirements Z hw fh powH read ?_ ?_
  · exact fun _ empty _ _ h => (h.elim fun x hx => empty x hx).elim
  intro E I E' sub hi ih ins L' union _
  by_cases old : M.mem I E
  · have eq := Z.1.eq_of_same_members E' E (fun x => (ins x).trans
      ⟨fun h => h.elim id (fun e => e.symm ▸ old),Or.inl⟩)
    subst E'
    exact ih L' union ⟨I,old⟩
  obtainₛ J',uj := ⟪⋃E⟫
  have part : TwoParts_d M L' I J' := by
    constructor
    · intro x
      rw [union x,uj x]
      constructor
      · rintro ⟨A,hA,hx⟩
        rcases (ins A).mp hA with h|rfl
        · exact .inr ⟨A,h,hx⟩
        exact .inl hx
      rintro (hx|⟨A,hA,hx⟩)
      · exact ⟨I,(ins I).mpr (.inr rfl),hx⟩
      exact ⟨A,(ins A).mpr (.inl hA),hx⟩
    intro x hx xj
    obtain_dep ⟨A,hA,xa⟩ := (uj x).mp xj
    exact old ((apart A I x (sub A hA) hi xa hx) ▸ hA)
  by_cases some : ∃ x, M.mem x E
  · have cj := clopen_finite_union Z hw (ZF.finite_subset_l pairs zf fh sub)
      (fun x h => cl x (sub x h)) uj
    exact side_partition Z enum onto hw py ord top names step big reg hy part (cl I hi) cj
      hp (dec I hi) (ih J' uj some)
  have eq := Z.1.eq_of_same_members L' I (fun x => (part.1 x).trans
    ⟨fun h => h.elim id (fun h' => ((uj x).mp h').elim fun A ha => (some ⟨A,ha.1⟩).elim),Or.inl⟩)
  exact eq.symm ▸ dec I hi

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
