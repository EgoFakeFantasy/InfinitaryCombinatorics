import Formalizations.CHBracket.OrdinalCritical

/-!
# Including the terminal cut

A level consists of its actual conditions. At the last level the
projection is the identity, also for the two lifted filtrations.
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

set_predicate Level_d / level_m (k B L i p) in S :=
  ⟪p ∈ B ∧ (Formula.satisfies_extensionalEq_iff_eq(i,k) ∨ rd_entry0_sat_l(i,p,L))⟫

set_predicate Restrict_d / restrict_m (k B R L i p a) in S :=
  ⟪Level_d(k,B,L,i,a) ∧ rd_entry0_sat_l(p,a,R) ∧ ∀ b ∈ B,
    Level_d(k,B,L,i,b) → rd_entry0_sat_l(p,b,R) → rd_entry0_sat_l(a,b,R)⟫

structure Filtration (S : Structure.{1}) where
  z : S.Models ZFC
  k : S.Domain
  B : S.Domain
  R : S.Domain
  L : S.Domain
  ord : S.IsOrdinal k
  laws : Laws_d (S := S) k B R L

namespace Filtration
variable (P : Filtration S) {i j p q r a b c x y : S.Domain}

abbrev Has (p) := S.mem p P.B
abbrev Le (p q) := Rd_entry_d p q P.R
abbrev Level (i p) := Level_d (S := S) P.k P.B P.L i p
abbrev Cut (i p q) := Restrict_d (S := S) P.k P.B P.R P.L i p q
abbrev Meet (p q a) := Meet_d (S := S) P.B P.R p q a
def Valid (i) := i = P.k ∨ S.mem i P.k

theorem small (h : P.Has p) : S.mem p P.k := P.laws.2.1.1 _ h
theorem refl (h : P.Has p) : P.Le p p := P.laws.1.1 p h
theorem trans (hp : P.Has p) (hq : P.Has q) (hr : P.Has r) (u : P.Le p q) (v : P.Le q r) :
    P.Le p r := P.laws.1.2.1 p hp q hq r hr u v
theorem anti (hp : P.Has p) (hq : P.Has q) (u : P.Le p q) (v : P.Le q p) :
    p = q := P.laws.1.2.2 p hp q hq u v

theorem total (h : P.Has p) : P.Level P.k p := ⟨h,.inl rfl⟩
theorem location (ne : i ≠ P.k) :
    P.Level i p ↔ P.Has p ∧ Rd_entry_d i p P.L :=
  and_congr_right fun _ => or_iff_right ne
theorem proper_cut (ne : i ≠ P.k) :
    P.Cut i p a ↔ Project_d (S := S) P.B P.R P.L i p a := by
  constructor
  · rintro ⟨⟨ha,e⟩,pa,g⟩
    exact ⟨ha,e.resolve_left ne,pa,fun b h t => g b h ⟨h,.inr t⟩⟩
  rintro ⟨ha,l,pa,g⟩
  exact ⟨⟨ha,.inr l⟩,pa,fun b h t => g b h (t.2.resolve_left ne)⟩

theorem level_mono (v : P.Valid j) (s : i = j ∨ S.mem i j) (t : P.Level i p) :
    P.Level j p := by
  rcases v with rfl|jk
  · exact P.total t.1
  rcases s with rfl|ij
  · exact t
  have m : i ≠ P.k := by
    rintro rfl
    exact KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l P.z)) P.k (P.ord.transitive _ jk _ ij)
  exact ⟨t.1,.inr (P.laws.2.1.2.2.1 j jk i ij p t.1 (t.2.resolve_left m))⟩

theorem self (t : P.Level i p) : P.Cut i p p :=
  ⟨t,P.refl t.1,fun _ _ _ h => h⟩

theorem unique (a₁ : P.Cut i p a) (a₂ : P.Cut i p b) : a = b :=
  P.anti a₁.1.1 a₂.1.1 (a₁.2.2 b a₂.1.1 a₂.1 a₂.2.1)
    (a₂.2.2 a a₁.1.1 a₁.1 a₁.2.1)

theorem meet_unique (u : P.Meet p q a) (v : P.Meet p q b) : a = b :=
  P.anti u.1 v.1 (v.2.2.2 a u.1 u.2.1 u.2.2.1) (u.2.2.2 b v.1 v.2.1 v.2.2.1)

theorem lift (v : P.Valid i) (hp : P.Has p) :
    ∃ a, P.Cut i p a ∧ ∀ q, P.Level i q → P.Le q a → ∃ r, P.Meet p q r ∧ P.Cut i r q := by
  rcases v with rfl|m
  · refine ⟨p,P.self (P.total hp),fun q t e =>
      ⟨q,⟨t.1,e,P.refl t.1,fun _ _ _ h => h⟩,P.self t⟩⟩
  have ne : i ≠ P.k := fun h => KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l P.z)) P.k (h ▸ m)
  obtain ⟨a,_,t,g⟩ := P.laws.2.2 i m p hp
  refine ⟨a,(P.proper_cut ne).mpr t,fun q l e => ?_⟩
  obtain ⟨r,_,u,b⟩ := g q l.1 (l.2.resolve_left ne) e
  exact ⟨r,u,(P.proper_cut ne).mpr b⟩

end Filtration
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
