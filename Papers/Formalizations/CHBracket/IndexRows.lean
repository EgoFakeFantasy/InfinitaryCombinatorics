import Formalizations.CHBracket.IndexProduct
import Formalizations.CHBracket.DiagonalRows
import Formalizations.CHBracket.LiftedFiltration

/-!
# Diagonals for first-order tests with indexed parameters

The first input can range over any subfamily of an internal list.
The test formula, interpreted in the transitive model, need not be
bounded. Only the resulting table of bits is transferred.

Haoxuan Ye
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
namespace TransitiveModel
variable (M : TransitiveModel S)
variable {V X Y F G A B C D E W P R T U H N K L J b i j k x y z a α β γ p q r s t u v : S.Domain}


variable {P : S.Domain → Prop}

theorem Listed.table {M : TransitiveModel S} (h : M.Listed κ P)
    (k : S.mem κ M.U) {n} (p : BinarySchema n) (ρ : Env M.X n) :
    ∃ T, S.mem T M.U ∧ ∀ x : M.X.Domain, P x.val →
      ∃ i, S.mem i κ ∧ ∀ y : M.X.Domain, S.mem y.val κ →
        (Rd_entry_d i y.val T ↔ p.denote ρ x y) := by
  obtain ⟨X,F,t,s⟩ := h
  let c : M.X.Domain := ⟨_,k⟩
  let d : M.X.Domain := ⟨_,t.set⟩
  let f : M.X.Domain := ⟨_,t.codes⟩
  have b := ZFCMinus.models_kp_l M.theory
  have sep : Sep_schema_d M.X := M.separation
  obtain ⟨R,r⟩ := schema_table b sep p ρ d c
  obtain ⟨B,q⟩ := KP.kprod_exists_l b c c
  obtainₛ T,m := ⟪w ∈ B | ∃ i y, kpair0_sat_l(w,i,y) ∧ ∃ x ∈ d,
    rd_entry0_sat_l(i,x,f) ∧ rd_entry0_sat_l(x,y,R)⟫ via sep
  have v := cut_table b q m
  refine ⟨_,T.property,fun x a => ?_⟩
  have u := s _ a
  obtain ⟨i,l,e⟩ := t.total _ u
  let j : M.X.Domain := ⟨_,M.down k l⟩
  refine ⟨_,l,fun y w => (M.entry j y T).symm.trans ((v.2 _ _).trans ?_)⟩
  constructor
  · rintro ⟨_,_,z,_,o,g⟩
    obtain rfl : z = x := Subtype.ext (t.unique _ l _ _ ((M.entry _ _ _).mp o) e)
    exact ((r.2 _ _).mp g).2.2
  exact fun g => ⟨l,w,x,u,(M.entry j x f).mpr e,(r.2 _ _).mpr ⟨u,w,g⟩⟩

end TransitiveModel

namespace Lifted

variable (T : Lifted S κ w)
variable {P : S.Domain → Prop}

def Eventually (L : S.Domain) (r : S.Domain → Prop) :=
  ∃ i, S.mem i κ ∧ ∀ y, S.mem y L → S.mem i y → r y

theorem diagonal_tests (h : T.M₁.Listed κ P)
    {n} (p : BinarySchema n) (ρ : Env T.M₁.X n) :
    ∃ L, S.mem L T.W.D ∧ ∀ x : T.M₁.X.Domain, P x.val →
      ∀ r : S.Domain → Prop, (∀ y : T.M₁.X.Domain, S.mem y.val κ →
        (p.denote ρ x y ↔ r y.val)) → T.W.single.Big r →
      Eventually (κ := κ) L r := by
  obtain ⟨R,g,f⟩ := h.table T.A.contains p ρ
  obtain ⟨L,l,e⟩ := T.A.diagonal_rows g
  refine ⟨_,l,fun x m r u a => ?_⟩
  obtain ⟨i,b,z⟩ := f _ m
  have read y (c : S.mem y κ) : Rd_entry_d i y R ↔ r y := by
    let j : T.M₁.X.Domain := ⟨_,T.M₁.down T.A.contains c⟩
    exact (z j c).trans (u j c)
  refine ⟨i,b,fun y v j => ?_⟩
  exact (read _ ((T.W.internal _ l).2 _ v)).mp
    (e _ v _ j ((T.W.single.congr read).mpr a))

theorem source_tests (h : T.M₀.Listed κ P)
    {n} (p : BinarySchema n) (ρ : Env T.M₀.X n) :
    ∃ L, S.mem L T.W.D ∧ ∀ x : T.M₀.X.Domain, P x.val →
      ∀ r : S.Domain → Prop, (∀ y : T.M₀.X.Domain, S.mem y.val κ →
        (p.denote ρ x y ↔ r y.val)) → T.W.single.Big r →
      Eventually (κ := κ) L r := by
  obtain ⟨R,g,f⟩ := h.table T.W.mem p ρ
  obtain ⟨L,l,e⟩ := T.W.diagonal_rows g
  refine ⟨_,l,fun x m r u a => ?_⟩
  obtain ⟨i,b,z⟩ := f _ m
  have read y (c : S.mem y κ) : Rd_entry_d i y R ↔ r y := by
    let j : T.M₀.X.Domain := ⟨_,T.W.small c⟩
    exact (z j c).trans (u j c)
  refine ⟨i,b,fun y v j => ?_⟩
  exact (read _ ((T.W.internal _ l).2 _ v)).mp
    (e _ v _ j ((T.W.single.congr read).mpr a))

end Lifted
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
