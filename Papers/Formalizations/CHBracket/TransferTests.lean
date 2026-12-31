import Formalizations.CHBracket.TransferFinite
import Formalizations.CHBracket.ColorAbsolute

/-!
# A first-order test for an entire family of continuations

Each node carries an open set. Over any earlier condition in the
parent set, each child has an extension at its own level below its
indicated condition. Every node is accessible densely over the root
condition. Selected nodes additionally enforce the colour constraint.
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
open Palette

namespace Transfer

set_predicate Reach_d / reach_m (k B R L j s V p) in S :=
  ⟪∃ q ∈ V, level_sat_l(k,B,L,j,q) ∧ rd_entry0_sat_l(q,s,R) ∧ rd_entry0_sat_l(q,p,R)⟫

set_predicate Access_d / access_m (k B R L i t j s V) in S :=
  ⟪∀ p ∈ B, level_sat_l(k,B,L,i,p) → rd_entry0_sat_l(p,t,R) → Reach_d(k,B,R,L,j,s,V,p)⟫

set_predicate Proceed_d / proceed_m (k B R L i U j s V) in S :=
  ⟪∀ p ∈ U, level_sat_l(k,B,L,i,p) → Reach_d(k,B,R,L,j,s,V,p)⟫

set_predicate Coloured_d / coloured_m (B R A i j K V) in S :=
  ⟪∀ p ∈ V, shade_sat_l(B,R,A,i,j,K,p)⟫

set_predicate Stamp_d / stamp_m (I D F x i s V) in S :=
  ⟪rd_entry0_sat_l(x,i,I) ∧ rd_entry0_sat_l(x,s,D) ∧ rd_entry0_sat_l(x,V,F) ∧
    ∀ U, rd_entry0_sat_l(x,U,F) → Formula.satisfies_extensionalEq_iff_eq(U,V)⟫

set_predicate Cert_d / cert_m (k B R L γ A K N E I D W z t F) in S :=
  ⟪∀ x ∈ N, ∃ i s U, Stamp_d(I,D,F,x,i,s,U) ∧ open_sat_l(B,R,U) ∧
    Access_d(k,B,R,L,γ,t,i,s,U) ∧ (x ∈ W → Coloured_d(B,R,A,z,γ,K,U)) ∧
    ∀ y ∈ N, rd_entry0_sat_l(x,y,E) → ∃ j r V, Stamp_d(I,D,F,y,j,r,V) ∧
      Proceed_d(k,B,R,L,i,U,j,r,V)⟫

set_predicate Fails_d / fails_m (k B R L γ A K N E I D W z t) in S :=
  ⟪¬ (∃ F, Cert_d(k,B,R,L,γ,A,K,N,E,I,D,W,z,t,F))⟫

variable {n : ℕ}

theorem reach_delta (k B R L j s V p : Term n) : (reach_m k B R L j s V p).IsDelta0 :=
  .existsMem _ <| .conj (level_delta ..) (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))

theorem access_delta (k B R L i t j s V : Term n) : (access_m k B R L i t j s V).IsDelta0 :=
  .forallMem _ <| .imp (level_delta ..) (.imp (rd_entry0_delta_l ..) (reach_delta ..))

theorem proceed_delta (k B R L i U j s V : Term n) : (proceed_m k B R L i U j s V).IsDelta0 :=
  .forallMem _ <| .imp (level_delta ..) (reach_delta ..)

theorem coloured_delta (B R A i j K V : Term n) : (coloured_m B R A i j K V).IsDelta0 :=
  .forallMem _ (shade_delta ..)

end Transfer

open Transfer
namespace TransitiveModel
variable (M : TransitiveModel S)

theorem access (k B R L i t j s V : M.X.Domain) :
    Access_d (S := M.X) k B R L i t j s V ↔ Access_d (S := S) k.val B.val R.val L.val i.val t.val j.val s.val V.val := by
  let ρ : Env M.X 9 := ⟨![k,B,R,L,i,t,j,s,V],fun _ => k⟩
  exact (access_sat_l M.ext ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8)).symm.trans
    ((M.delta (access_delta ..) ρ).trans (access_sat_l M.z.1 _ _ _ _ _ _ _ _ _ _))

theorem proceed (k B R L i U j s V : M.X.Domain) :
    Proceed_d (S := M.X) k B R L i U j s V ↔ Proceed_d (S := S) k.val B.val R.val L.val i.val U.val j.val s.val V.val := by
  let ρ : Env M.X 9 := ⟨![k,B,R,L,i,U,j,s,V],fun _ => k⟩
  exact (proceed_sat_l M.ext ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8)).symm.trans
    ((M.delta (proceed_delta ..) ρ).trans (proceed_sat_l M.z.1 _ _ _ _ _ _ _ _ _ _))

theorem coloured (B R A i j K V : M.X.Domain) :
    Coloured_d (S := M.X) B R A i j K V ↔ Coloured_d (S := S) B.val R.val A.val i.val j.val K.val V.val := by
  let ρ : Env M.X 7 := ⟨![B,R,A,i,j,K,V],fun _ => B⟩
  exact (coloured_sat_l M.ext ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6)).symm.trans
    ((M.delta (coloured_delta ..) ρ).trans (coloured_sat_l M.z.1 _ _ _ _ _ _ _ _))

end TransitiveModel
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
