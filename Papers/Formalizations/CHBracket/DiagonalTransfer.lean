import Formalizations.CHBracket.TransferKeys
import Formalizations.CHBracket.TransferEvaluation
import Formalizations.CHBracket.IndexRows

/-!
# One diagonal for every listed finite pattern

For each old row and each trial, the first model asks for a
certificate. Uniformity uses the list of pattern data, independently
of the generic that will select the deciding root.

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
open Palette
open TransitiveModel

namespace Lifted.Tables
open Transfer
variable {T : Lifted S κ w} {C : T.Tables} {d K r g b N E I D W : S.Domain}
    (c : T.Paint d) (sK : S.MemberSubset K d) (X : T.M₀.X.Domain)
    {P : S.Domain → Prop}

def Supported (P : S.Domain → Prop) (N E I D W : S.Domain) :=
  P N ∧ P E ∧ P I ∧ P D ∧ P W

namespace Pattern
variable (t : C.Pattern b N E I D W)

def ColumnPass (F : T.M₀.X.Domain) (g i : S.Domain) :=
  ∀ u, Trial_d (S := S) T.ground.B T.ground.R F.val g i u →
    Success (N := N) (E := E) (I := I) (D := D) (W := W) (K := K) c i u

def Recorded (X F : T.M₀.X.Domain) (r : S.Domain) :=
  Reflection.Column_d (S := S) κ T.ground.B X.val r F.val

include sK in
def testEnv : Env T.M₁.X 8 :=
  ⟨![T.A.j T.W.K,T.A.j T.B,T.A.j T.R,T.A.j T.L,T.A.firstPoint,T.A.j c.A,
    T.A.j X,T.A.j (c.param sK)], fun _ => T.A.firstPoint⟩

def testFormula : BinarySchema 8 :=
  { code := closedₛ pass_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9) (.bound 1) .newest }

include t sK in
theorem test_key (h : Supported P N E I D W) (m : T.ground.Has g) (l : S.mem r κ)
    {F : T.M₀.X.Domain} (q : Recorded X F r) :
    ∃ z : T.M₁.X.Domain, Keys κ P z.val ∧ ∀ y : T.M₁.X.Domain, S.mem y.val κ →
      (testFormula.denote (testEnv c sK X) z y ↔
        ColumnPass (N := N) (E := E) (I := I) (D := D) (W := W) (K := K) c F g y.val) := by
  have a := T.ground.small m
  obtain ⟨z,u,p⟩ := make_key T.M₁ (T.atPoint a) (T.atPoint l)
    ⟨_,t.n⟩ ⟨_,t.emem⟩ ⟨_,t.imem⟩ ⟨_,t.dmem⟩ ⟨_,t.wmem⟩ a l
    h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
  refine ⟨z,u,fun y v => ?_⟩
  have read : testFormula.denote (testEnv c sK X) z y ↔
      Pass_d (S := T.M₁.X) (T.A.j T.W.K) (T.A.j T.B) (T.A.j T.R) (T.A.j T.L)
        T.A.firstPoint (T.A.j c.A) (T.A.j X) (T.A.j (c.param sK)) z y := by
    simp only [testFormula,BinarySchema.denote_iff,Definitional.ClosedFormula.erase_of_open]
    exact pass_sat_l T.M₁.ext (((testEnv c sK X).push z).push y)
      (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9)
      (.bound 1) .newest
  refine read.trans ((pass_iff _ _ _ _ _ _ _ _ _ p).trans ?_)
  have good (j : T.M₁.X.Domain) :
      (∃ f, Cert_d (S := T.M₁.X) (T.A.j T.W.K) (T.A.j T.B) (T.A.j T.R) (T.A.j T.L)
        T.A.firstPoint (T.A.j c.A) (T.A.j (c.param sK)) ⟨_,t.n⟩ ⟨_,t.emem⟩
          ⟨_,t.imem⟩ ⟨_,t.dmem⟩ ⟨_,t.wmem⟩ y j f) ↔
      Success (N := N) (E := E) (I := I) (D := D) (W := W) (K := K) c y.val j.val := by
    have eq f := T.M₁.cert (T.A.j T.W.K) (T.A.j T.B) (T.A.j T.R) (T.A.j T.L)
      T.A.firstPoint (T.A.j c.A) (T.A.j (c.param sK)) ⟨_,t.n⟩ ⟨_,t.emem⟩
        ⟨_,t.imem⟩ ⟨_,t.dmem⟩ ⟨_,t.wmem⟩ y j f
    constructor
    · rintro ⟨f,o⟩
      have l := (eq f).mp o
      rw [c.param₁ sK] at l
      exact ⟨_,f.property,l⟩
    rintro ⟨_,k,o⟩
    refine ⟨⟨_,k⟩,(eq _).mpr ?_⟩
    rw [c.param₁ sK]
    exact o
  constructor
  · intro b' j ja
    have k := T.ground.small ja.1
    exact (good (T.atPoint k)).mp
      (b' _ k ((T.test_column q a v l k).mpr ja))
  intro b' j k o
  exact (good j).mpr (b' _ ((T.test_column q a v l k).mp o))

end Pattern

open Pattern

def Certified (C : T.Tables) (K : S.Domain) (P : S.Domain → Prop) (L : S.Domain) :=
  ∀ r g, S.mem r κ → T.ground.Has g → ∀ F : T.M₀.X.Domain, Recorded X F r →
  ∀ b N E I D W, C.Pattern b N E I D W → Supported P N E I D W →
    T.W.single.Big (ColumnPass (N := N) (E := E) (I := I) (D := D) (W := W) (K := K) c F g) →
    Eventually (κ := κ) L (ColumnPass (N := N) (E := E) (I := I) (D := D) (W := W) (K := K) c F g)

include sK in
theorem certified (C : T.Tables) (h : T.M₁.Listed κ P) :
    ∃ L, S.mem L T.W.D ∧ Certified c X C K P L := by
  have q := listed_keys T.A.contains T.W.start h
  obtain ⟨L,l,e⟩ := T.diagonal_tests q testFormula (testEnv c sK X)
  refine ⟨L,l,fun r g m a F k b N E I D W t y => ?_⟩
  obtain ⟨z,u,v⟩ := t.test_key c sK X y a m k
  exact e _ u _ v

end Lifted.Tables

end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
