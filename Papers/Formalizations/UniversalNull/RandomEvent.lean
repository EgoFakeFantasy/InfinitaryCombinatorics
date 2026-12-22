import Formalizations.UniversalNull.RandomRect

/-! The least regular open containing the conditions with second coordinate
inside an old clopen meets every positive first-coordinate cylinder. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}

variable {A B C E F G H I J K L S U W Y v u z : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs

open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
variable {N O e o : M.Domain}

open InfinitaryCombinatorics.Formalizations.UniversalNull.Insertion
open Guardrail.Prediction
open YesMetaZFC.SetTheory.Internal


section
variable (M : Structure.{u})

set_predicate IncludesRect_d / includesRect_m (B R A C k u Y) in M :=
  ⟪∀ x ∈ C, ∀ p s, kpair_sat_l(x,p,s) → rect_sat_l(B,R,A,k,u,p,s) → x ∈ Y⟫

set_predicate Event_d / event_m (B R A C D k u E) in M :=
  ⟪E ∈ D ∧ includesRect_sat_l(B,R,A,C,k,u,E) ∧
    ∀ Y ∈ D, includesRect_sat_l(B,R,A,C,k,u,Y) → E ⊆ Y⟫
end

include Z in
theoremₛ event_exists (B R A k u : M.Domain) (reg : Forest.Regular_d M C S D V z) :
    ∃ E, Event_d M B R A C D k u E := by
  obtainₛ E,cut := ⟪x ∈ C | ∀ Y ∈ D, includesRect_sat_l(B,R,A,C,k,u,Y) → x ∈ Y⟫
  refine ⟨E,(reg.1 E).mpr ⟨?_,?_,?_⟩,?_,?_⟩
  · exact fun x h => ⟨((cut x).mp h).1,proper Z ((cut x).mp h).1⟩
  · intro x y hx yx he
    refine (cut y).mpr ⟨yx.1,?_⟩
    exact fun Y hy inc => ((reg.1 Y).mp hy).2.1 x y hx yx (((cut x).mp he).2 Y hy inc)
  · intro x hx ne dense
    refine (cut x).mpr ⟨hx,?_⟩
    intro Y hy inc
    apply ((reg.1 Y).mp hy).2.2 x hx ne
    intro y yx
    obtain_dep ⟨v,vy,he⟩ := dense y yx
    exact ⟨v,vy,((cut v).mp he).2 Y hy inc⟩
  · exact fun x hx p s xs good => (cut x).mpr ⟨hx,fun _ _ inc => inc x hx p s xs good⟩
  exact fun Y hy inc x he => ((cut x).mp he).2 Y hy inc

theoremₛ event_unique (h : Event_d M B R A C D k u E) (l : Event_d M B R A C D k u L)
    (ext : Extensional M) : E = L :=
  ext.eq_of_same_members E L fun x => ⟨h.2.2 L l.1 l.2.1 x,l.2.2 E h.1 h.2.1 x⟩

theoremₛ independent (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hw : M.IsOmega w) (py : pow P w) (ord : Cond_order_d M B R B)
    (hb : M.mem b B) (top : ∀ p, M.mem p B → ent p b R)
    (names : FactorNames_d M B R A T t) (pool : Name_pool_d M B A t W)
    (step : Two_step_d M B R B b A T W C S)
    (ck : Check_d M b w k) (nk : Name_d M B k) (cu : Check_d M b U u) (nu : Name_d M B u)
    (cl : Clopen_d M w P U) (pos : ∃ y, M.mem y U)
    (small : Forest.Regular_d M B R K H z) (reg : Forest.Regular_d M C S D V z)
    (alg : BooleanZF.Cba_d pairs D V z) (read : ∀ x p, ent x p f ↔ M.mem x C ∧ ∃ s, KPair_d M x p s)
    (emb : Embedding_d pairs C f K H z D V F Y) (event : Event_d M B R A C D k u E)
    (xy : ent X L F) (ne : X ≠ z) (meet : BooleanZF.Meet_d pairs D V E L m) : m ≠ z := by
  obtain ⟨hx,pull⟩ := (emb.2.1 X L).mp xy
  obtain_dep ⟨p,px⟩ := nonempty_open Z small ne
  have hp := (((small.1 X).mp hx).1 p px).1
  obtain_dep ⟨s,x,xs,xc,good⟩ := rectangle Z enum onto hw py ord hb top names pool step ck nk cu nu cl pos hp
  have xe := event.2.1 x xc p s xs good
  have xl := (pull x).mpr ⟨xc,proper Z xc,p,(read x p).mpr ⟨xc,s,xs⟩,px⟩
  have xm := (ropen_meet_values_l zf reg.1 reg.2.2 alg.toBoolean_d event.1
    (emb.1.function.output_mem_of_pairMember xy) meet x).mpr ⟨xe,xl⟩
  exact fun eq => reg.2.1 x (eq ▸ xm)

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
