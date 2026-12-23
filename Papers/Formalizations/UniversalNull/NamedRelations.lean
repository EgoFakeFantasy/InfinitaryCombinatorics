import Formalizations.UniversalNull.ResidualReading
import YesMetaZFC.SetTheory.Foundation

/-! A universe-polymorphic version of the library's graph reading.
Natural numbers and clopens live below the universe of the final
algebra. The pair convention is the original Kuratowski convention. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open scoped InfinitaryCombinatorics.Forcing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Forcing.Boolean (Name Reads)

variable {B : Type u} [CompleteBooleanAlgebra B]

variable {P T : Viewer B → Prop} {v a b : B} {I : Type u} {J : Type}
    {R : (U : Viewer B) → U.model.Domain → Prop}

section
variable (G : Structure.{u})
set_predicate EdgeRel_d / edgeRel_m (f x y) in G :=
  ⟪∃ p ∈ f, kpair_sat_l(p,x,y)⟫

set_predicate TernaryRel_d / ternaryRel_m (f x y z) in G :=
  ⟪∃ p, kpair_sat_l(p,x,y) ∧ EdgeRel_d(f,p,z)⟫
end

theorem Visible.pair (p x y : Name B) :
    Visible (fun U => KPair_d U.model (U.proj p) (U.proj x) (U.proj y)) := by
  let ρ := (Boolean.args x y).push p
  refine ⟨Boolean.value ρ (kpair_m (.bound 0) (.bound 1) (.bound 2)),fun U => ?_⟩
  rw [← U.truth,kpair_sat_l U.model U.extensional]
  rfl

theorem exists_namePair (x y : Name B) :
    ∃ p : Name B, Under ⊤ (fun U => KPair_d U.model (U.proj p) (U.proj x) (U.proj y)) := by
  let R := fun (U : Viewer B) p => KPair_d U.model p (U.proj x) (U.proj y)
  apply (under_ex (R := R) fun p => Visible.pair p x y).mp
  intro U _
  let K := kpair_interpretation_l U.model U.extensional
    (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l U.models_zfc)))
  exact K.total _ _

def namePair (x y : Name B) : Name B := (exists_namePair x y).choose

theorem pair_proj (U : Viewer B) (x y : Name B) :
    KPair_d U.model (U.proj (namePair x y)) (U.proj x) (U.proj y) :=
  (exists_namePair x y).choose_spec U U.top

theorem proj_pair_iff (U : Viewer B) (x y z t : Name B) :
    U.proj (namePair x y) = U.proj (namePair z t) ↔
      U.proj x = U.proj z ∧ U.proj y = U.proj t := by
  constructor
  · intro e
    have k := pair_proj U x y
    rw [e] at k
    exact kpair_injective_l _ k (pair_proj U z t)
  rintro ⟨a,b⟩
  have k := pair_proj U x y
  rw [a,b] at k
  exact kpair_unique_l _ U.extensional k (pair_proj U z t)

def edgeValue (f x y : Name B) : B := Name.mem (namePair x y) f

theorem edge_read (f x y : Name B) :
    Reads (edgeValue f x y)
      (fun U => EdgeRel_d U.model (U.proj f) (U.proj x) (U.proj y)) := by
  intro U
  rw [edgeValue,← U.mem]
  refine ⟨fun h => ⟨_,h,pair_proj U x y⟩,?_⟩
  rintro ⟨p,h,e⟩
  exact (kpair_unique_l U.model U.extensional e (pair_proj U x y)) ▸ h

theorem Visible.edge (f x y : Name B) :
    Visible (fun U => EdgeRel_d U.model (U.proj f) (U.proj x) (U.proj y)) :=
  ⟨_,edge_read f x y⟩

theorem ternary_proj (U : Viewer B) (f x y z : Name B) :
    TernaryRel_d U.model (U.proj f) (U.proj x) (U.proj y) (U.proj z) ↔
      EdgeRel_d U.model (U.proj f) (U.proj (namePair x y)) (U.proj z) := by
  refine ⟨?_,fun h => ⟨_,pair_proj U x y,h⟩⟩
  rintro ⟨p,e,h⟩
  exact (kpair_unique_l U.model U.extensional e (pair_proj U x y)) ▸ h

theorem Visible.ternary (f x y z : Name B) :
    Visible (fun U => TernaryRel_d U.model (U.proj f) (U.proj x) (U.proj y) (U.proj z)) :=
  (Visible.edge f (namePair x y) z).congr fun U => (ternary_proj U f x y z).symm

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
