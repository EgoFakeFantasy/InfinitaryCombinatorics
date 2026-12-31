import Formalizations.CHBracket.InternalRectangles
import Formalizations.CHBracket.RankedReadings

/-!
# Recovering an indexed relation in the first ultrapower

First code rows by a bounded ordinal. The image of the code in
the first ultrapower agrees with it on both bounded coordinates.
Decoding uses separation and an index relation already in that model.

Haoxuan Ye
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open InfinitaryCombinatorics.Forcing InfinitaryCombinatorics.Forcing.Boolean
open Cardinal Cubical Cubical.Ramsey

variable {κ : Cardinal.{0}}
open CountableModels CountableModels.SetForcing Constructible.Universe
variable {M : Structure.{1}}
open Cubical.Ramsey.Relative Cubical.Ramsey.Relative.Alternating
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport

namespace Mixed
variable (A : Mixed M)
open Cuts YesMetaZFC.SetTheory.InnerModel

namespace Setup
variable {A : Mixed M} {d : M.Domain} {c : A.N.Domain} (t : A.Setup d c)
open Independent

open Axiomatization Axiomatization.Inside

variable {t : A.Setup d c} {α β X F G E : M.Domain}

theorem Ranked.indexed_relation (h : t.Ranked) (a : M.mem α A.length)
    (b : M.mem β A.length) (idx : t.T.M₁.Indexed α X F)
    (e : ∀ p, M.mem p E → ∃ x, M.mem x X ∧ ∃ y, M.mem y β ∧ KPair_d M p x y) :
    M.mem E t.T.M₁.U := by
  have z := ZFC.models_zf_l A.P.z
  obtain ⟨P,p⟩ := KP.kprod_exists_l A.ground_kp α β
  obtainₛ U,u := ⟪r ∈ P | ∃ i j, kpair0_sat_l(r,i,j) ∧
    ∃ x ∈ X, rd_entry0_sat_l(i,x,F) ∧ rd_entry0_sat_l(x,j,E)⟫
  have m := cut_table A.ground_kp p u
  let r : t.T.M₀.X.Domain := ⟨_,h.ordinal_relation a b m.1⟩
  apply idx.decode (t.T.M₁.down t.T.A.contains a) (t.T.M₁.down t.T.A.contains b)
    (t.T.A.j r).property e
  intro i k x l n y v
  have i' := t.T.W.ord.transitive _ a _ k
  have y' := t.T.W.ord.transitive _ b _ v
  have eq := t.T.j₁.entry ⟨_,t.T.W.small i'⟩ ⟨_,t.T.W.small y'⟩ r
  change Rd_entry_d i y U ↔ Rd_entry_d (t.T.A.j ⟨i,_⟩).val
    (t.T.A.j ⟨y,_⟩).val (t.T.A.j r).val at eq
  rw [t.T.A.fixes i',t.T.A.fixes y'] at eq
  refine eq.symm.trans ((m.2 i y).trans ⟨?_,fun g => ⟨k,v,x,l,n,g⟩⟩)
  rintro ⟨_,_,q,_,s,g⟩
  exact idx.unique _ k q x s n ▸ g

end Setup
end Mixed
end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end
