import Formalizations.CHBracket.MarkedSequence

/-!
# Internal graphs for Boolean values

Read columns of a decision table as regular open sets. The graph
of all these columns is again a set of the same ground.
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

set_predicate Column_d / column_m (B F U V) in S :=
  ⟪∀ d, d ∈ V ↔ d ∈ B ∧ rd_entry0_sat_l(d,U,F)⟫

namespace System
variable (P : System S J) {U V W : S.Domain}

theorem last_early (last : ∀ p, P.Has p → P.Level i p) (o : P.Open U) :
    P.Early i U := by
  intro p t a _ g
  have eq := P.unique (P.self (last p (o.1 _ t))) g
  exact eq ▸ t

theorem neg_unique (v : P.Neg U V) (w : P.Neg U W) : V = W :=
  P.z.1.eq_of_same_members V W (fun p => (v p).trans (w p).symm)

end System

namespace Marking
variable {P Q : System S J} (m : Marking P Q)
variable {U V W A X F G H d e r E : S.Domain}

theorem column_open (k : S.mem i J) (f : m.MaximalAt i F)
    (u : Q.Open U) (a : Q.Early i U) (v : Column_d (S := S) P.B F U V) :
    P.Open V ∧ P.Early i V := by
  refine ⟨⟨fun _ h => ((v _).mp h).1,?_,?_⟩,?_⟩
  · intro d h e l r
    obtain ⟨t,x⟩ := (v d).mp h
    exact (v _).mpr ⟨l,m.down f.1 t x l r⟩
  · intro d h g
    refine (v _).mpr ⟨h,m.regular k f h u a ?_⟩
    intro e n l
    obtain ⟨y,z,t,b⟩ := g _ n l
    exact ⟨y,z,t,((v _).mp b).2⟩
  intro d h e l r
  obtain ⟨t,x⟩ := (v d).mp h
  exact (v _).mpr ⟨l,m.restrict f.1 t x r⟩

theorem columns (k : S.mem i J) (f : m.MaximalAt i F)
    (last : ∀ p, Q.Has p → Q.Level i p) {K N} (s : Q.Algebra K) (t : P.Algebra N) :
    ∃ G, Fn0_d K N G ∧
      ∀ U V, Rd_entry_d U V G ↔ Q.Open U ∧ Column_d (S := S) P.B F U V := by
  have Z := P.zf
  let B := P.B
  let I := kp_pair_l P.kp
  obtainₛ G,fn,g := ⟪U ∈ K ↦ V ∈ N | column_sat_l(B,F,U,V)⟫ using I
  case total =>
    intro U _
    obtainₛ V, h := ⟪d ∈ B | rd_entry0_sat_l(d,U,F)⟫
    exact ⟨V,h⟩
  case unique =>
    intro _ _ V W v w
    exact P.z.1.eq_of_same_members V W (fun d => (v d).trans (w d).symm)
  case bound =>
    intro U V u v
    have o := (s _).mp u
    exact (t _).mpr (m.column_open k f o (Q.last_early last o) v).1
  exact ⟨G,fn0_of_function_l P.kp fn,fun U V => (g _ _).trans (and_congr (s _) Iff.rfl)⟩

theorem column_agreement (k : S.mem i J) (f : m.MaximalAt i F) (g : m.Accepts j G)
    (s : Includes_d (S := S) P.B F G) (o : Q.Open U) (u : Q.Early i U)
    (h : Column_d (S := S) P.B G U V) : Column_d (S := S) P.B F U V :=
  fun d => (h d).trans (and_congr_right fun x => (m.agree k f g s x o u).symm)

theorem column_neg (k : S.mem i J) (f : m.MaximalAt i F) (o : Q.Open U) (u : Q.Early i U)
    (n : Q.Neg U V) (a : Column_d (S := S) P.B F U X) (b : Column_d (S := S) P.B F V W) :
    P.Neg X W := by
  intro d
  refine (b d).trans (and_congr_right (fun h => (m.complement k f h o u n).trans ?_))
  exact ⟨fun g e l r t => g e l r ((a _).mp t).2,
    fun g e l r t => g e l r ((a _).mpr ⟨l,t⟩)⟩

theorem column_meet (k : S.mem i J) (f : m.MaximalAt i F) (o : Q.Open U) (u : Q.Early i U)
    (p : Q.Open V) (v : Q.Early i V) (t : Inter_d (S := S) U V W) {Y}
    (a : Column_d (S := S) P.B F U X) (b : Column_d (S := S) P.B F V Y)
    (c : Column_d (S := S) P.B F W A) : Inter_d (S := S) X Y A := by
  intro d
  rw [a d,b d,c d]
  constructor
  · rintro ⟨h,r⟩
    obtain ⟨x,y⟩ := (m.intersection k f h o u p v t).mp r
    exact ⟨⟨h,x⟩,h,y⟩
  rintro ⟨⟨h,x⟩,_,y⟩
  exact ⟨h,(m.intersection k f h o u p v t).mpr ⟨x,y⟩⟩

end Marking
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
