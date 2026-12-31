import Formalizations.CHBracket.CutProjection
import Formalizations.CHBracket.CutMarking

/-!
# Coherent restricted graphs and the projection inequality

We use the canonical copies of the short algebras inside the full
algebras. A restriction is an actual ground graph. The pointwise
projection inequality is the one needed in the backwards induction
over splitting assignments.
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
variable {J i j p q a b c x y : S.Domain}

namespace Hom
variable {P Q : System S J} {m : Marking P Q} (π : Hom m)
variable {U V W X Y D E F G d e : S.Domain}

def At (i F) := ∀ U V, Rd_entry_d U V F ↔ π.Maps U V ∧ Q.Early i U

theorem restriction (k : S.mem i J) :
    ∃ D E F, (∀ U, S.mem U D ↔ Q.Open U ∧ Q.Early i U) ∧
      (∀ V, S.mem V E ↔ P.Open V ∧ P.Early i V) ∧ Fn0_d D E F ∧ π.At i F := by
  have Z := P.zf
  let K := π.dom
  let N := π.ran
  let B := Q.B
  let R := Q.R
  let L := Q.L
  let B' := P.B
  let R' := P.R
  let L' := P.L
  let g := π.graph
  let I := kp_pair_l P.kp
  obtainₛ D, s := ⟪U ∈ K | early_sat_l(B,R,L,i,U)⟫
  obtainₛ E, t := ⟪V ∈ N | early_sat_l(B',R',L',i,V)⟫
  obtainₛ F,fn,h := ⟪U ∈ D ↦ V ∈ E | rd_entry0_sat_l(U,V,g)⟫ using I
  case total =>
    intro U u
    exact π.total ((π.input _).mp ((s _).mp u).1)
  case unique =>
    intro _ _ _ _ a b
    exact π.unique a b
  case bound =>
    intro U V u v
    exact (t _).mpr ⟨(π.fn.bound_l v).2,π.early k v ((s _).mp u).2⟩
  refine ⟨D,E,F,fun _ => (s _).trans (and_congr (π.input _) Iff.rfl),
    fun _ => (t _).trans (and_congr (π.output _) Iff.rfl),fn0_of_function_l P.kp fn,?_⟩
  intro U V
  exact (h _ _).trans ⟨fun a => ⟨a.2,((s _).mp a.1).2⟩,
    fun a => ⟨(s _).mpr ⟨(π.fn.bound_l a.1).1,a.2⟩,a.1⟩⟩

theorem extends_cut (k : S.mem i J) (l : S.mem j J) (ij : i = j ∨ S.mem i j)
    (u : π.At i F) (v : π.At j G) (h : Rd_entry_d U V F) : Rd_entry_d U V G := by
  obtain ⟨t,e⟩ := (u _ _).mp h
  exact (v _ _).mpr ⟨t,Q.early_mono k l ij (π.domain t) e⟩

theorem pr_inequality (k : S.mem i J) (a : π.Maps U V)
    (b : Q.Pr i U W) (c : π.Maps W X) (d : P.Pr i V Y) : S.MemberSubset Y X :=
  P.pr_least k (π.range a) d (π.range c) (π.early k c (Q.pr_early k b))
    (π.mono a c (Q.pr_le (π.domain a) b))

theorem project_hit (k : S.mem i J) (a : π.Maps U V)
    (b : Q.Pr i U W) (c : π.Maps W X) (h : S.mem d V) (t : P.Cut i d e) : S.mem e X :=
  π.early k c (Q.pr_early k b) d (π.mono a c (Q.pr_le (π.domain a) b) d h) e t.1 t

theorem project_root (k : S.mem i J) (id : m.Identifies i) (a : π.Maps U V)
    (b : Q.Pr i U W) (h : S.mem d V) (t : P.Cut i d e) (g : m.Maps e p) : S.mem p W := by
  obtain ⟨X,c⟩ := π.total (Q.pr_open k (π.domain a) b)
  exact (π.initial k id g c (Q.pr_early k b)).mp (π.project_hit k a b c h t)

end Hom

namespace Lifted.Tables
variable {T : Lifted S κ w} (C : T.Tables)

theorem ordinal (u : S.mem i C.J) : S.IsOrdinal i := by
  rcases ((C.scope _).mp u).2 with rfl|v
  · exact T.first.ord
  exact T.first.ord.mem v

theorem hom : Nonempty (Hom C.marking) :=
  C.marking.hom (fun _ => C.ordinal) C.last_mem (fun i k => ((C.scope i).mp k).2) C.terminal.2

end Lifted.Tables
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
