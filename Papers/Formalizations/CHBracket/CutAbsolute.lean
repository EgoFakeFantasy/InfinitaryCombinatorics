import Formalizations.CHBracket.CutClosedFamily
import Formalizations.CHBracket.OrdinalAbsoluteness
import Formalizations.CHBracket.OrdinalFiltration

/-!
# Absolute definitions of Boolean values and projection

The presentation of the second forcing and its original level table
are available in the second ultrapower. The product and its marking
are not parameters of these definitions.
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

namespace Alternating
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.Model.Forcing.Internal
variable {S : Structure.{1}} (Z : S.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "pairs" => kpair_interpretation_l S (And.left Z) (KP.exists_pair (ZF.modelsKP zf))

namespace Cuts
variable {w κ : S.Domain}

set_predicate ConeAt_d / coneAt_m (B R p x) in S :=
  ⟪∀ y ∈ B, rd_entry0_sat_l(y,x,R) → ∃ z ∈ B, rd_entry0_sat_l(z,y,R) ∧ rd_entry0_sat_l(z,p,R)⟫

set_predicate ProjectAt_d / projectAt_m (k B R L i U p) in S :=
  ⟪∀ q ∈ B, rd_entry0_sat_l(q,p,R) → ∀ a ∈ B, Restrict_d(k,B,R,L,i,q,a) →
    ∃ x ∈ U, rd_entry0_sat_l(x,a,R)⟫

variable {n : ℕ}

theorem level_delta (k B L i p : Term n) : (level_m k B L i p).IsDelta0 :=
  .conj (.mem ..) (.disj (.atom ..) (rd_entry0_delta_l ..))

theorem restrict_delta (k B R L i p a : Term n) : (restrict_m k B R L i p a).IsDelta0 :=
  .conj (level_delta ..) <| .conj (rd_entry0_delta_l ..) <| .forallMem _ <|
    .imp (level_delta ..) (.imp (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))

theorem coneAt_delta (B R p x : Term n) : (coneAt_m B R p x).IsDelta0 :=
  .forallMem _ <| .imp (rd_entry0_delta_l ..) <| .existsMem _ <|
    .conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)

theorem projectAt_delta (k B R L i U p : Term n) : (projectAt_m k B R L i U p).IsDelta0 :=
  .forallMem _ <| .imp (rd_entry0_delta_l ..) <| .forallMem _ <|
    .imp (restrict_delta ..) <| .existsMem _ (rd_entry0_delta_l ..)

theorem open_delta (B R U : Term n) : (open_m B R U).IsDelta0 :=
  .conj (.atom ..) <| .conj
    (.forallMem _ <| .forallMem _ <| .imp (rd_entry0_delta_l ..) (.mem ..)) <|
    .forallMem _ <| .imp
      (.forallMem _ <| .imp (rd_entry0_delta_l ..) <| .existsMem _ <|
        .conj (rd_entry0_delta_l ..) (.mem ..)) (.mem ..)

namespace TransitiveModel
variable (M : TransitiveModel S)

theorem separation : Sep_schema_d M.X := by
  intro n φ ρ A
  have s := M.theory.2 _ (.separation φ) ρ.free
  exact (Axioms.Schema.separation_sat_iff_d ρ φ).mp
    ((Formula.satisfies_forallClosure_iff ρ.free (Axioms.Schema.separationCore φ)).mp
      s ρ.bound) A

theorem cone (B R p x : M.X.Domain) :
    ConeAt_d (S := M.X) B R p x ↔ ConeAt_d (S := S) B.val R.val p.val x.val := by
  let ρ : Env M.X 4 := ⟨![B,R,p,x],fun _ => B⟩
  exact (coneAt_sat_l M.ext ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3)).symm.trans
    ((M.delta (coneAt_delta ..) ρ).trans (coneAt_sat_l M.z.1 _ _ _ _ _))

theorem projection (k B R L i U p : M.X.Domain) :
    ProjectAt_d (S := M.X) k B R L i U p ↔ ProjectAt_d (S := S) k.val B.val R.val L.val i.val U.val p.val := by
  let ρ : Env M.X 7 := ⟨![k,B,R,L,i,U,p],fun _ => k⟩
  exact (projectAt_sat_l M.ext ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6)).symm.trans
    ((M.delta (projectAt_delta ..) ρ).trans (projectAt_sat_l M.z.1 _ _ _ _ _ _ _ _))

theorem regular (B R U : M.X.Domain) :
    Open_d (S := M.X) B R U ↔ Open_d (S := S) B.val R.val U.val := by
  let ρ : Env M.X 3 := ⟨![B,R,U],fun _ => B⟩
  exact (open_sat_l M.ext ρ (.bound 0) (.bound 1) (.bound 2)).symm.trans
    ((M.delta (open_delta ..) ρ).trans (open_sat_l M.z.1 _ _ _ _))

theorem restriction (k B R L i p a : M.X.Domain) :
    Restrict_d (S := M.X) k B R L i p a ↔ Restrict_d (S := S) k.val B.val R.val L.val i.val p.val a.val := by
  let ρ : Env M.X 7 := ⟨![k,B,R,L,i,p,a],fun _ => k⟩
  exact (restrict_sat_l M.ext ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6)).symm.trans
    ((M.delta (restrict_delta ..) ρ).trans (restrict_sat_l M.z.1 _ _ _ _ _ _ _ _))

theorem separated {B V : M.X.Domain} {f : S.Domain → Prop}
    (t : ∀ p : M.X.Domain, M.X.mem p V ↔ M.X.mem p B ∧ f p.val) :
    ∀ p, S.mem p V.val ↔ S.mem p B.val ∧ f p := by
  intro p
  exact ⟨fun h => (t ⟨_,M.down V.property h⟩).mp h,
    fun h => (t ⟨_,M.down B.property h.1⟩).mpr h⟩

theorem inter {U V} (u : S.mem U M.U) (v : S.mem V M.U) :
    ∃ W, S.mem W M.U ∧ Inter_d (S := S) U V W := by
  let X : M.X.Domain := ⟨_,u⟩
  let Y : M.X.Domain := ⟨_,v⟩
  have sep : Sep_schema_d M.X := M.separation
  obtainₛ W, w := ⟪p ∈ X | p ∈ Y⟫ via sep
  exact ⟨W.val,W.property,M.separated (B := X) (V := W) (f := fun x => S.mem x V) w⟩

end TransitiveModel
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
