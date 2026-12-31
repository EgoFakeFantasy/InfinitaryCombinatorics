import Formalizations.CHBracket.CutRegular

/-!
# Initial subalgebras as regular open sets of the short posets

Trace and inverse image under restriction are mutually inverse.
The argument also works for a nonseparative order.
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

set_predicate TraceAt_d / traceAt_m (X U V) in S :=
  ⟪∀ p, p ∈ V ↔ p ∈ X ∧ p ∈ U⟫

set_predicate Pull_d / pull_m (B R L i V U) in S :=
  ⟪∀ p, p ∈ U ↔ p ∈ B ∧ ∃ a ∈ B, Project_d(B,R,L,i,p,a) ∧ a ∈ V⟫

namespace System
variable (P : System S J) {X U V W : S.Domain}

def Segment (i X) := ∀ p, S.mem p X ↔ P.Level i p
abbrev Pull (i V U) := Pull_d (S := S) P.B P.R P.L i V U
abbrev Slice (X U) := Open_d (S := S) X P.R U

theorem segment (i) : ∃ X, P.Segment i X := by
  have Z := P.zf
  let B := P.B
  let L := P.L
  obtainₛ X, x := ⟪p ∈ B | rd_entry0_sat_l(i,p,L)⟫
  exact ⟨X,x⟩

theorem trace (k : S.mem i J) (s : P.Segment i X) (o : P.Open U) (e : P.Early i U) :
    ∃ V, P.Slice X V ∧ TraceAt_d (S := S) X U V ∧ P.Pull i V U := by
  have Z := P.zf
  obtainₛ V, v := ⟪p ∈ X | p ∈ U⟫
  refine ⟨V,⟨fun _ h => ((v _).mp h).1,?_,?_⟩,v,?_⟩
  · intro p h q t r
    exact (v q).mpr ⟨t,o.2.1 _ ((v p).mp h).2 _ ((s _).mp t).1 r⟩
  · intro p h d
    have g := (s _).mp h
    refine (v _).mpr ⟨h,o.2.2 _ g.1 ?_⟩
    intro q t r
    obtain ⟨a,c⟩ := P.cut k t
    obtain ⟨b,l,w,y⟩ := d _ ((s _).mpr (P.level c)) (P.least c g r)
    obtain ⟨z,j,f,u⟩ := P.extend k t c ((s _).mp l) w
    exact ⟨z,j,f,o.2.1 _ ((v _).mp y).2 _ j (P.weaker u)⟩
  intro p
  constructor
  · intro h
    have hp := o.1 _ h
    obtain ⟨a,t⟩ := P.cut k hp
    exact ⟨hp,a,t.1,t,(v _).mpr ⟨(s _).mpr (P.level t),e _ h _ t.1 t⟩⟩
  rintro ⟨hp,a,_,t,h⟩
  exact o.2.1 _ ((v _).mp h).2 _ hp (P.weaker t)

theorem pull_read (t : P.Pull i V U) (hp : P.Has p) (g : P.Cut i p a) :
    S.mem p U ↔ S.mem a V := by
  refine (t p).trans ⟨?_,fun h => ⟨hp,a,g.1,g,h⟩⟩
  rintro ⟨_,b,_,u,h⟩
  exact P.unique u g ▸ h

theorem pull (k : S.mem i J) (s : P.Segment i X) (o : P.Slice X V) :
    ∃ U, P.Open U ∧ P.Early i U ∧ TraceAt_d (S := S) X U V ∧ P.Pull i V U := by
  have Z := P.zf
  let B := P.B
  let R := P.R
  let L := P.L
  obtainₛ U, t := ⟪p ∈ B | ∃ a ∈ B, Project_d(B,R,L,i,p,a) ∧ a ∈ V⟫
  have mem {x} (c : P.Level i x) : S.mem x X := (s _).mpr c
  refine ⟨U,⟨fun _ h => ((t _).mp h).1,?_,?_⟩,?_,?_,t⟩
  · intro p h q m e
    obtain ⟨l,a,_,u,b⟩ := (t _).mp h
    obtain ⟨z,g⟩ := P.cut k m
    exact (P.pull_read t m g).mpr (o.2.1 _ b _ (mem (P.level g)) (P.project_le m l e g u))
  · intro p h d
    obtain ⟨a,g⟩ := P.cut k h
    refine (P.pull_read t h g).mpr (o.2.2 _ (mem (P.level g)) ?_)
    intro q m e
    obtain ⟨z,j,r,u⟩ := P.extend k h g ((s _).mp m) e
    obtain ⟨y,l,b,c⟩ := d z j r
    obtain ⟨x,f⟩ := P.cut k l
    exact ⟨x,mem (P.level f),P.project_le l j b f u,(P.pull_read t l f).mp c⟩
  · intro p h a n g
    exact (P.pull_read t n (P.self (P.level g))).mpr (P.pull_read t ((t _).mp h).1 g |>.mp h)
  intro p
  constructor
  · intro h
    have c := (s _).mp (o.1 _ h)
    exact ⟨o.1 _ h,(P.pull_read t c.1 (P.self c)).mpr h⟩
  rintro ⟨m,h⟩
  have c := (s _).mp m
  exact (P.pull_read t c.1 (P.self c)).mp h

theorem pull_unique (u : P.Pull i V U) (v : P.Pull i V W) : U = W :=
  P.z.1.eq_of_same_members _ _ fun p => (u p).trans (v p).symm

end System
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
