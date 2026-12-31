import RandomLive
import RandomReaders

/-! Selecting a name and reading it back along genuine prefix generics. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace RandomIteration
open RandomCode RandomTree CantorMass RowQuotient RandomGame YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs

local_alias "mark" => Bounding.Mark_d M
local_alias "tagged" => RandomTree.Tag_d M
variable {d₀ : Nat} {Ω : M.Domain → Prop}
local_alias "later" => extension_l M zf B R B Ω

include Z in
/-- Convert a solution for each prefix generic into one name. No
coherence of the provisional choices between generics is required. -/
theoremₛ select_at (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (row : Row_stage_d M α B R b) (hm : M.mem m B)
    (φ : UnarySchema d₀) (env : Env M d₀) (names : ∀ i, Name_d M B (env.bound i))
    (solve : ∀ U, Generic_d M B R B U → U m →
      ∀ η : Env (extension_l M zf B R B U) d₀,
        (∀ i, Qval_d M B R B U (env.bound i) (η.bound i)) → ∃ y, φ.denote η y) :
    ∃ t, Name_d M B t ∧ Forces_d M B R B φ.code.erase (env.push t) m := by
  have nz : m ≠ B := fun e => KP.mem_irrefl_d kp B (e ▸ hm)
  obtain_dep ⟨t,nt,_,pick⟩ := maximum_l row.order Z φ env names
  refine ⟨t,nt,(pick m hm nz).mp ?_⟩
  apply forces_countable_l row.order zf enum onto (.existsE φ.code.erase)
    φ.code.closed env names hm nz
  intro U gen gm η val
  obtain_dep ⟨x,ok⟩ := solve U gen gm η val
  exact (Formula.satisfies_exists_iff _ _).mpr ⟨x,(UnarySchema.denote_iff φ η x).mp ok⟩

theoremₛ read_at (row : Row_stage_d M α B R b)
    (φ : UnarySchema d₀) {env : Env M d₀}
    (forced : Forces_d M B R B φ.code.erase (env.push t) m)
    (gen : Generic_d M B R B Ω) (gm : Ω m)
    (η : Env (later) d₀) (val : ∀ i, Qval_d M B R B Ω (env.bound i) (η.bound i))
    {y : (later).Domain} (ty : Qval_d M B R B Ω t y) : φ.denote η y :=
  (UnarySchema.denote_iff φ η y).mpr
    ((forcing_closed_truth_l zf row.order gen φ.code.erase φ.code.closed
      (env.push t) (η.push y) (Fin.cases ty val)).mp ⟨m,gm,forced⟩)

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate Realize_d / realize_m (a G g) in M using I :=
  ⟪∃ w B D V H p l i Y, context_sat_l(a,w,B,D,V,H,p,l,i,Y) ∧
    ∃ F, batch_sat_l(w,B,D,V,H,p,l,i,Y,G,g,F)⟫

set_predicate Planned_d / planned_m (a G K F) in M using I :=
  ⟪∃ w B D V H p l i Y, context_sat_l(a,w,B,D,V,H,p,l,i,Y) ∧
    ∃ g, batch_sat_l(w,B,D,V,H,p,l,i,Y,G,g,F) ∧ RandomCode.reads_sat_l(G,g,K)⟫
end

noncomputable def aReal : UnarySchema 2 :=
  { code := closedₛ realize_m (.bound 2) (.bound 1) .newest }

noncomputable def aPlan : UnarySchema 3 :=
  { code := closedₛ planned_m (.bound 3) (.bound 2) (.bound 1) .newest }

theoremₛ real_iff (η : Env M 2)
    (data : Context_d M (η.bound 1) w B D V H p l i Y) (g : M.Domain) :
    aReal.denote η g ↔ ∃ F, Batch_d pairs w B D V H p l i Y (η.bound 0) g F := by
  have law : aReal.denote η g ↔ Realize_d pairs (η.bound 1) (η.bound 0) g := by
    unfold aReal
    exact readₛ realize_sat_l pairs Z.1 (η.push g) (.bound 2) (.bound 1) .newest
  refine law.trans ⟨?_,fun h => ⟨w,B,D,V,H,p,l,i,Y,data,h⟩⟩
  rintro ⟨_,_,_,_,_,_,_,_,_,other,h⟩
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := context_coords data other
  exact h

theoremₛ plan_iff (η : Env M 3)
    (data : Context_d M (η.bound 2) w B D V H p l i Y) (F : M.Domain) :
    aPlan.denote η F ↔ ∃ g, Batch_d pairs w B D V H p l i Y (η.bound 1) g F ∧
      Reads_d M (η.bound 1) g (η.bound 0) := by
  have law : aPlan.denote η F ↔ Planned_d pairs (η.bound 2) (η.bound 1) (η.bound 0) F := by
    unfold aPlan
    exact readₛ planned_sat_l pairs Z.1 (η.push F) (.bound 3) (.bound 2) (.bound 1) .newest
  refine law.trans ⟨?_,fun h => ⟨w,B,D,V,H,p,l,i,Y,data,h⟩⟩
  rintro ⟨_,_,_,_,_,_,_,_,_,other,h⟩
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := context_coords data other
  exact h

end RandomIteration
end InfinitaryCombinatorics.CountableSupport
